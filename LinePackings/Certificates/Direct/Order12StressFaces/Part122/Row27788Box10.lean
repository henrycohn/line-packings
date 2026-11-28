module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27788_10_start : Option (Grid 12) := box27788_10_startRows.map Grid.ofRows
private theorem box27788_10_start_eq : (some (angleStart row27788Pattern row27788Cuts (207482242207841, 207851678114774))) = box27788_10_start := by decide +kernel

private def box27788_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_start.bind (run row27788Orientation.signs 6 0x321084302130704282714390))).map Grid.toRows)
private def box27788_10_gram0_run0 : Option (Grid 12) := box27788_10_gram0_run0Rows.map Grid.ofRows
private theorem box27788_10_gram0_run0_eq : (box27788_10_start.bind (run row27788Orientation.signs 6 0x321084302130704282714390)) = box27788_10_gram0_run0 := by decide +kernel

private theorem box27788_10_gram0_run : box27788_10_start.bind (run row27788Orientation.signs 6 0x321084302130704282714390) = box27788_10_gram0_run0 :=
  box27788_10_gram0_run0_eq

private def box27788_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram0_run0 0 0 4 8 (-108543896761503) false).map Grid.toRows)
private def box27788_10_gram0_left : Option (Grid 12) := box27788_10_gram0_leftRows.map Grid.ofRows
private theorem box27788_10_gram0_left_eq : splitChild? row27788Orientation.signs box27788_10_gram0_run0 0 0 4 8 (-108543896761503) false = box27788_10_gram0_left := by decide +kernel

private def box27788_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram0_run0 0 0 4 8 (-108543896761503) true).map Grid.toRows)
private def box27788_10_gram0_right : Option (Grid 12) := box27788_10_gram0_rightRows.map Grid.ofRows
private theorem box27788_10_gram0_right_eq : splitChild? row27788Orientation.signs box27788_10_gram0_run0 0 0 4 8 (-108543896761503) true = box27788_10_gram0_right := by decide +kernel

private def box27788_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891844381))).map Grid.toRows)
private def box27788_10_gram1_run0 : Option (Grid 12) := box27788_10_gram1_run0Rows.map Grid.ofRows
private theorem box27788_10_gram1_run0_eq : (box27788_10_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891844381)) = box27788_10_gram1_run0 := by decide +kernel

private theorem box27788_10_gram1_run : box27788_10_gram0_left.bind (run row27788Orientation.signs 8 0xb37192302130b1943240b49891844381) = box27788_10_gram1_run0 :=
  box27788_10_gram1_run0_eq

private def box27788_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram1_run0 0 0 3 4 (93574138147856) false).map Grid.toRows)
private def box27788_10_gram1_left : Option (Grid 12) := box27788_10_gram1_leftRows.map Grid.ofRows
private theorem box27788_10_gram1_left_eq : splitChild? row27788Orientation.signs box27788_10_gram1_run0 0 0 3 4 (93574138147856) false = box27788_10_gram1_left := by decide +kernel

private def box27788_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram1_run0 0 0 3 4 (93574138147856) true).map Grid.toRows)
private def box27788_10_gram1_right : Option (Grid 12) := box27788_10_gram1_rightRows.map Grid.ofRows
private theorem box27788_10_gram1_right_eq : splitChild? row27788Orientation.signs box27788_10_gram1_run0 0 0 3 4 (93574138147856) true = box27788_10_gram1_right := by decide +kernel

private def box27788_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram1_left.bind (run row27788Orientation.signs 32 0x914390439742403143909240213092b79742b2814031439092403240213092b790439742b28140314390924032402130b19480939843924391439043923140313240))).map Grid.toRows)
private def box27788_10_gram2_run0 : Option (Grid 12) := box27788_10_gram2_run0Rows.map Grid.ofRows
private theorem box27788_10_gram2_run0_eq : (box27788_10_gram1_left.bind (run row27788Orientation.signs 32 0x914390439742403143909240213092b79742b2814031439092403240213092b790439742b28140314390924032402130b19480939843924391439043923140313240)) = box27788_10_gram2_run0 := by decide +kernel

private def box27788_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram2_run0.bind (run row27788Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27788_10_gram2_run32 : Option (Grid 12) := box27788_10_gram2_run32Rows.map Grid.ofRows
private theorem box27788_10_gram2_run32_eq : (box27788_10_gram2_run0.bind (run row27788Orientation.signs 1 0x9143)) = box27788_10_gram2_run32 := by decide +kernel

private theorem box27788_10_gram2_run : box27788_10_gram1_left.bind (run row27788Orientation.signs 33 0x914390439742403143909240213092b79742b2814031439092403240213092b790439742b28140314390924032402130b19480939843924391439043923140313240) = box27788_10_gram2_run32 :=
  run_from_eq row27788Orientation.signs 32 1 0x914390439742403143909240213092b79742b2814031439092403240213092b790439742b28140314390924032402130b19480939843924391439043923140313240 box27788_10_gram2_run0_eq (box27788_10_gram2_run32_eq)

private def box27788_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram2_run32 0 0 4 8 (-144112426364824) false).map Grid.toRows)
private def box27788_10_gram2_left : Option (Grid 12) := box27788_10_gram2_leftRows.map Grid.ofRows
private theorem box27788_10_gram2_left_eq : splitChild? row27788Orientation.signs box27788_10_gram2_run32 0 0 4 8 (-144112426364824) false = box27788_10_gram2_left := by decide +kernel

private def box27788_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram2_run32 0 0 4 8 (-144112426364824) true).map Grid.toRows)
private def box27788_10_gram2_right : Option (Grid 12) := box27788_10_gram2_rightRows.map Grid.ofRows
private theorem box27788_10_gram2_right_eq : splitChild? row27788Orientation.signs box27788_10_gram2_run32 0 0 4 8 (-144112426364824) true = box27788_10_gram2_right := by decide +kernel

private def box27788_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram2_left.bind (run row27788Orientation.signs 21 0x421042b940b992b721b77194b0729742b281903197a8b498b19892b782947094a7849784918498418430))).map Grid.toRows)
private def box27788_10_gram3_run0 : Option (Grid 12) := box27788_10_gram3_run0Rows.map Grid.ofRows
private theorem box27788_10_gram3_run0_eq : (box27788_10_gram2_left.bind (run row27788Orientation.signs 21 0x421042b940b992b721b77194b0729742b281903197a8b498b19892b782947094a7849784918498418430)) = box27788_10_gram3_run0 := by decide +kernel

private theorem box27788_10_gram3_run : box27788_10_gram2_left.bind (run row27788Orientation.signs 21 0x421042b940b992b721b77194b0729742b281903197a8b498b19892b782947094a7849784918498418430) = box27788_10_gram3_run0 :=
  box27788_10_gram3_run0_eq

def box27788_10_gram3 : Tree 12 := .close 21 0x421042b940b992b721b77194b0729742b281903197a8b498b19892b782947094a7849784918498418430
private theorem box27788_10_gram3_checked : box27788_10_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_10_gram3_run (by decide +kernel)

private def box27788_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram2_right.bind (run row27788Orientation.signs 4 0xb07192b770949784))).map Grid.toRows)
private def box27788_10_gram4_run0 : Option (Grid 12) := box27788_10_gram4_run0Rows.map Grid.ofRows
private theorem box27788_10_gram4_run0_eq : (box27788_10_gram2_right.bind (run row27788Orientation.signs 4 0xb07192b770949784)) = box27788_10_gram4_run0 := by decide +kernel

private theorem box27788_10_gram4_run : box27788_10_gram2_right.bind (run row27788Orientation.signs 4 0xb07192b770949784) = box27788_10_gram4_run0 :=
  box27788_10_gram4_run0_eq

private def box27788_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram4_run0 0 0 3 4 (71973195074284) false).map Grid.toRows)
private def box27788_10_gram4_left : Option (Grid 12) := box27788_10_gram4_leftRows.map Grid.ofRows
private theorem box27788_10_gram4_left_eq : splitChild? row27788Orientation.signs box27788_10_gram4_run0 0 0 3 4 (71973195074284) false = box27788_10_gram4_left := by decide +kernel

private def box27788_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram4_run0 0 0 3 4 (71973195074284) true).map Grid.toRows)
private def box27788_10_gram4_right : Option (Grid 12) := box27788_10_gram4_rightRows.map Grid.ofRows
private theorem box27788_10_gram4_right_eq : splitChild? row27788Orientation.signs box27788_10_gram4_run0 0 0 3 4 (71973195074284) true = box27788_10_gram4_right := by decide +kernel

private def box27788_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram4_left.bind (run row27788Orientation.signs 14 0xb490b420b294b0727032b2818271823132402140b094709440939043))).map Grid.toRows)
private def box27788_10_gram5_run0 : Option (Grid 12) := box27788_10_gram5_run0Rows.map Grid.ofRows
private theorem box27788_10_gram5_run0_eq : (box27788_10_gram4_left.bind (run row27788Orientation.signs 14 0xb490b420b294b0727032b2818271823132402140b094709440939043)) = box27788_10_gram5_run0 := by decide +kernel

private theorem box27788_10_gram5_run : box27788_10_gram4_left.bind (run row27788Orientation.signs 14 0xb490b420b294b0727032b2818271823132402140b094709440939043) = box27788_10_gram5_run0 :=
  box27788_10_gram5_run0_eq

def box27788_10_gram5 : Tree 12 := .close 14 0xb490b420b294b0727032b2818271823132402140b094709440939043
private theorem box27788_10_gram5_checked : box27788_10_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_10_gram5_run (by decide +kernel)

private def box27788_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram4_right.bind (run row27788Orientation.signs 24 0xb094b493b372b072734270424290b42092b7b2947094b0729742b28182718231924032402130b394b094214340313240))).map Grid.toRows)
private def box27788_10_gram6_run0 : Option (Grid 12) := box27788_10_gram6_run0Rows.map Grid.ofRows
private theorem box27788_10_gram6_run0_eq : (box27788_10_gram4_right.bind (run row27788Orientation.signs 24 0xb094b493b372b072734270424290b42092b7b2947094b0729742b28182718231924032402130b394b094214340313240)) = box27788_10_gram6_run0 := by decide +kernel

private theorem box27788_10_gram6_run : box27788_10_gram4_right.bind (run row27788Orientation.signs 24 0xb094b493b372b072734270424290b42092b7b2947094b0729742b28182718231924032402130b394b094214340313240) = box27788_10_gram6_run0 :=
  box27788_10_gram6_run0_eq

def box27788_10_gram6 : Tree 12 := .close 24 0xb094b493b372b072734270424290b42092b7b2947094b0729742b28182718231924032402130b394b094214340313240
private theorem box27788_10_gram6_checked : box27788_10_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram6_run (by decide +kernel)

def box27788_10_gram4 : Tree 12 := .split 4 0xb07192b770949784 3 4 (71973195074284) box27788_10_gram5 box27788_10_gram6
private theorem box27788_10_gram4_checked : box27788_10_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_10_gram4_run box27788_10_gram4_left_eq box27788_10_gram4_right_eq box27788_10_gram5_checked box27788_10_gram6_checked

def box27788_10_gram2 : Tree 12 := .split 33 0x914390439742403143909240213092b79742b2814031439092403240213092b790439742b28140314390924032402130b19480939843924391439043923140313240 4 8 (-144112426364824) box27788_10_gram3 box27788_10_gram4
private theorem box27788_10_gram2_checked : box27788_10_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_10_gram2_run box27788_10_gram2_left_eq box27788_10_gram2_right_eq box27788_10_gram3_checked box27788_10_gram4_checked

private def box27788_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram1_right.bind (run row27788Orientation.signs 29 0x40b9b072b420b2947094b07297427042b2814231213092b77094978482439742b2819240324084302130b094b083b17380437342923140313240))).map Grid.toRows)
private def box27788_10_gram7_run0 : Option (Grid 12) := box27788_10_gram7_run0Rows.map Grid.ofRows
private theorem box27788_10_gram7_run0_eq : (box27788_10_gram1_right.bind (run row27788Orientation.signs 29 0x40b9b072b420b2947094b07297427042b2814231213092b77094978482439742b2819240324084302130b094b083b17380437342923140313240)) = box27788_10_gram7_run0 := by decide +kernel

private theorem box27788_10_gram7_run : box27788_10_gram1_right.bind (run row27788Orientation.signs 29 0x40b9b072b420b2947094b07297427042b2814231213092b77094978482439742b2819240324084302130b094b083b17380437342923140313240) = box27788_10_gram7_run0 :=
  box27788_10_gram7_run0_eq

def box27788_10_gram7 : Tree 12 := .close 29 0x40b9b072b420b2947094b07297427042b2814231213092b77094978482439742b2819240324084302130b094b083b17380437342923140313240
private theorem box27788_10_gram7_checked : box27788_10_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram7_run (by decide +kernel)

def box27788_10_gram1 : Tree 12 := .split 8 0xb37192302130b1943240b49891844381 3 4 (93574138147856) box27788_10_gram2 box27788_10_gram7
private theorem box27788_10_gram1_checked : box27788_10_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_10_gram1_run box27788_10_gram1_left_eq box27788_10_gram1_right_eq box27788_10_gram2_checked box27788_10_gram7_checked

private def box27788_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_10_gram8_run0 : Option (Grid 12) := box27788_10_gram8_run0Rows.map Grid.ofRows
private theorem box27788_10_gram8_run0_eq : (box27788_10_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_10_gram8_run0 := by decide +kernel

private theorem box27788_10_gram8_run : box27788_10_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_10_gram8_run0 :=
  box27788_10_gram8_run0_eq

private def box27788_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram8_run0 0 0 3 4 (125472224959788) false).map Grid.toRows)
private def box27788_10_gram8_left : Option (Grid 12) := box27788_10_gram8_leftRows.map Grid.ofRows
private theorem box27788_10_gram8_left_eq : splitChild? row27788Orientation.signs box27788_10_gram8_run0 0 0 3 4 (125472224959788) false = box27788_10_gram8_left := by decide +kernel

private def box27788_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram8_run0 0 0 3 4 (125472224959788) true).map Grid.toRows)
private def box27788_10_gram8_right : Option (Grid 12) := box27788_10_gram8_rightRows.map Grid.ofRows
private theorem box27788_10_gram8_right_eq : splitChild? row27788Orientation.signs box27788_10_gram8_run0 0 0 3 4 (125472224959788) true = box27788_10_gram8_right := by decide +kernel

private def box27788_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27788_10_gram9_run0 : Option (Grid 12) := box27788_10_gram9_run0Rows.map Grid.ofRows
private theorem box27788_10_gram9_run0_eq : (box27788_10_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240)) = box27788_10_gram9_run0 := by decide +kernel

private theorem box27788_10_gram9_run : box27788_10_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240) = box27788_10_gram9_run0 :=
  box27788_10_gram9_run0_eq

private def box27788_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram9_run0 0 0 4 8 (-68571038580923) false).map Grid.toRows)
private def box27788_10_gram9_left : Option (Grid 12) := box27788_10_gram9_leftRows.map Grid.ofRows
private theorem box27788_10_gram9_left_eq : splitChild? row27788Orientation.signs box27788_10_gram9_run0 0 0 4 8 (-68571038580923) false = box27788_10_gram9_left := by decide +kernel

private def box27788_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram9_run0 0 0 4 8 (-68571038580923) true).map Grid.toRows)
private def box27788_10_gram9_right : Option (Grid 12) := box27788_10_gram9_rightRows.map Grid.ofRows
private theorem box27788_10_gram9_right_eq : splitChild? row27788Orientation.signs box27788_10_gram9_run0 0 0 4 8 (-68571038580923) true = box27788_10_gram9_right := by decide +kernel

private def box27788_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274))).map Grid.toRows)
private def box27788_10_gram10_run0 : Option (Grid 12) := box27788_10_gram10_run0Rows.map Grid.ofRows
private theorem box27788_10_gram10_run0_eq : (box27788_10_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274)) = box27788_10_gram10_run0 := by decide +kernel

private theorem box27788_10_gram10_run : box27788_10_gram9_left.bind (run row27788Orientation.signs 5 0xba74a7849784b2848274) = box27788_10_gram10_run0 :=
  box27788_10_gram10_run0_eq

private def box27788_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram10_run0 0 0 3 4 (86887744548585) false).map Grid.toRows)
private def box27788_10_gram10_left : Option (Grid 12) := box27788_10_gram10_leftRows.map Grid.ofRows
private theorem box27788_10_gram10_left_eq : splitChild? row27788Orientation.signs box27788_10_gram10_run0 0 0 3 4 (86887744548585) false = box27788_10_gram10_left := by decide +kernel

private def box27788_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram10_run0 0 0 3 4 (86887744548585) true).map Grid.toRows)
private def box27788_10_gram10_right : Option (Grid 12) := box27788_10_gram10_rightRows.map Grid.ofRows
private theorem box27788_10_gram10_right_eq : splitChild? row27788Orientation.signs box27788_10_gram10_run0 0 0 3 4 (86887744548585) true = box27788_10_gram10_right := by decide +kernel

private def box27788_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram10_left.bind (run row27788Orientation.signs 32 0xb490b42040b99043b07240314390b420b294b09470949043b0729742924092b7b29470949742403143909240b2a992b7a2878243974240314390924032404093924390439231))).map Grid.toRows)
private def box27788_10_gram11_run0 : Option (Grid 12) := box27788_10_gram11_run0Rows.map Grid.ofRows
private theorem box27788_10_gram11_run0_eq : (box27788_10_gram10_left.bind (run row27788Orientation.signs 32 0xb490b42040b99043b07240314390b420b294b09470949043b0729742924092b7b29470949742403143909240b2a992b7a2878243974240314390924032404093924390439231)) = box27788_10_gram11_run0 := by decide +kernel

private def box27788_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram11_run0.bind (run row27788Orientation.signs 3 0xb490b42040b9))).map Grid.toRows)
private def box27788_10_gram11_run32 : Option (Grid 12) := box27788_10_gram11_run32Rows.map Grid.ofRows
private theorem box27788_10_gram11_run32_eq : (box27788_10_gram11_run0.bind (run row27788Orientation.signs 3 0xb490b42040b9)) = box27788_10_gram11_run32 := by decide +kernel

private theorem box27788_10_gram11_run : box27788_10_gram10_left.bind (run row27788Orientation.signs 35 0xb490b42040b99043b07240314390b420b294b09470949043b0729742924092b7b29470949742403143909240b2a992b7a2878243974240314390924032404093924390439231) = box27788_10_gram11_run32 :=
  run_from_eq row27788Orientation.signs 32 3 0xb490b42040b99043b07240314390b420b294b09470949043b0729742924092b7b29470949742403143909240b2a992b7a2878243974240314390924032404093924390439231 box27788_10_gram11_run0_eq (box27788_10_gram11_run32_eq)

def box27788_10_gram11 : Tree 12 := .close 35 0xb490b42040b99043b07240314390b420b294b09470949043b0729742924092b7b29470949742403143909240b2a992b7a2878243974240314390924032404093924390439231
private theorem box27788_10_gram11_checked : box27788_10_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_10_gram11_run (by decide +kernel)

private def box27788_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram10_right.bind (run row27788Orientation.signs 14 0x40b9b072b420b294b094b072b2a992b7a28770949742924092314031))).map Grid.toRows)
private def box27788_10_gram12_run0 : Option (Grid 12) := box27788_10_gram12_run0Rows.map Grid.ofRows
private theorem box27788_10_gram12_run0_eq : (box27788_10_gram10_right.bind (run row27788Orientation.signs 14 0x40b9b072b420b294b094b072b2a992b7a28770949742924092314031)) = box27788_10_gram12_run0 := by decide +kernel

private theorem box27788_10_gram12_run : box27788_10_gram10_right.bind (run row27788Orientation.signs 14 0x40b9b072b420b294b094b072b2a992b7a28770949742924092314031) = box27788_10_gram12_run0 :=
  box27788_10_gram12_run0_eq

def box27788_10_gram12 : Tree 12 := .close 14 0x40b9b072b420b294b094b072b2a992b7a28770949742924092314031
private theorem box27788_10_gram12_checked : box27788_10_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram12_run (by decide +kernel)

def box27788_10_gram10 : Tree 12 := .split 5 0xba74a7849784b2848274 3 4 (86887744548585) box27788_10_gram11 box27788_10_gram12
private theorem box27788_10_gram10_checked : box27788_10_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_10_gram10_run box27788_10_gram10_left_eq box27788_10_gram10_right_eq box27788_10_gram11_checked box27788_10_gram12_checked

private def box27788_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27788_10_gram13_run0 : Option (Grid 12) := box27788_10_gram13_run0Rows.map Grid.ofRows
private theorem box27788_10_gram13_run0_eq : (box27788_10_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784)) = box27788_10_gram13_run0 := by decide +kernel

private theorem box27788_10_gram13_run : box27788_10_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784) = box27788_10_gram13_run0 :=
  box27788_10_gram13_run0_eq

def box27788_10_gram13 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27788_10_gram13_checked : box27788_10_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram13_run (by decide +kernel)

def box27788_10_gram9 : Tree 12 := .split 4 0x9230213091433240 4 8 (-68571038580923) box27788_10_gram10 box27788_10_gram13
private theorem box27788_10_gram9_checked : box27788_10_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_10_gram9_run box27788_10_gram9_left_eq box27788_10_gram9_right_eq box27788_10_gram10_checked box27788_10_gram13_checked

private theorem box27788_10_gram14_run : box27788_10_gram8_right.bind (run row27788Orientation.signs 0 0x0) = box27788_10_gram8_right :=
  run_from_zero row27788Orientation.signs 0 box27788_10_gram8_right

private def box27788_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram8_right 0 0 4 8 (-68571038580923) false).map Grid.toRows)
private def box27788_10_gram14_left : Option (Grid 12) := box27788_10_gram14_leftRows.map Grid.ofRows
private theorem box27788_10_gram14_left_eq : splitChild? row27788Orientation.signs box27788_10_gram8_right 0 0 4 8 (-68571038580923) false = box27788_10_gram14_left := by decide +kernel

private def box27788_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram8_right 0 0 4 8 (-68571038580923) true).map Grid.toRows)
private def box27788_10_gram14_right : Option (Grid 12) := box27788_10_gram14_rightRows.map Grid.ofRows
private theorem box27788_10_gram14_right_eq : splitChild? row27788Orientation.signs box27788_10_gram8_right 0 0 4 8 (-68571038580923) true = box27788_10_gram14_right := by decide +kernel

private def box27788_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381))).map Grid.toRows)
private def box27788_10_gram15_run0 : Option (Grid 12) := box27788_10_gram15_run0Rows.map Grid.ofRows
private theorem box27788_10_gram15_run0_eq : (box27788_10_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381)) = box27788_10_gram15_run0 := by decide +kernel

private theorem box27788_10_gram15_run : box27788_10_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381) = box27788_10_gram15_run0 :=
  box27788_10_gram15_run0_eq

private def box27788_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram15_run0 0 0 3 4 (149174671484662) false).map Grid.toRows)
private def box27788_10_gram15_left : Option (Grid 12) := box27788_10_gram15_leftRows.map Grid.ofRows
private theorem box27788_10_gram15_left_eq : splitChild? row27788Orientation.signs box27788_10_gram15_run0 0 0 3 4 (149174671484662) false = box27788_10_gram15_left := by decide +kernel

private def box27788_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_10_gram15_run0 0 0 3 4 (149174671484662) true).map Grid.toRows)
private def box27788_10_gram15_right : Option (Grid 12) := box27788_10_gram15_rightRows.map Grid.ofRows
private theorem box27788_10_gram15_right_eq : splitChild? row27788Orientation.signs box27788_10_gram15_run0 0 0 3 4 (149174671484662) true = box27788_10_gram15_right := by decide +kernel

private def box27788_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram15_left.bind (run row27788Orientation.signs 15 0xb07270427032b2813241823142312130b194b09491432143904340313240))).map Grid.toRows)
private def box27788_10_gram16_run0 : Option (Grid 12) := box27788_10_gram16_run0Rows.map Grid.ofRows
private theorem box27788_10_gram16_run0_eq : (box27788_10_gram15_left.bind (run row27788Orientation.signs 15 0xb07270427032b2813241823142312130b194b09491432143904340313240)) = box27788_10_gram16_run0 := by decide +kernel

private theorem box27788_10_gram16_run : box27788_10_gram15_left.bind (run row27788Orientation.signs 15 0xb07270427032b2813241823142312130b194b09491432143904340313240) = box27788_10_gram16_run0 :=
  box27788_10_gram16_run0_eq

def box27788_10_gram16 : Tree 12 := .close 15 0xb07270427032b2813241823142312130b194b09491432143904340313240
private theorem box27788_10_gram16_checked : box27788_10_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27788_10_gram16_run (by decide +kernel)

private def box27788_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram15_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_10_gram17_run0 : Option (Grid 12) := box27788_10_gram17_run0Rows.map Grid.ofRows
private theorem box27788_10_gram17_run0_eq : (box27788_10_gram15_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_10_gram17_run0 := by decide +kernel

private theorem box27788_10_gram17_run : box27788_10_gram15_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_10_gram17_run0 :=
  box27788_10_gram17_run0_eq

def box27788_10_gram17 : Tree 12 := .close 1 0x8043
private theorem box27788_10_gram17_checked : box27788_10_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram17_run (by decide +kernel)

def box27788_10_gram15 : Tree 12 := .split 5 0xb08380434031b3944381 3 4 (149174671484662) box27788_10_gram16 box27788_10_gram17
private theorem box27788_10_gram15_checked : box27788_10_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27788_10_gram15_run box27788_10_gram15_left_eq box27788_10_gram15_right_eq box27788_10_gram16_checked box27788_10_gram17_checked

private def box27788_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_10_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27788_10_gram18_run0 : Option (Grid 12) := box27788_10_gram18_run0Rows.map Grid.ofRows
private theorem box27788_10_gram18_run0_eq : (box27788_10_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784)) = box27788_10_gram18_run0 := by decide +kernel

private theorem box27788_10_gram18_run : box27788_10_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784) = box27788_10_gram18_run0 :=
  box27788_10_gram18_run0_eq

def box27788_10_gram18 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27788_10_gram18_checked : box27788_10_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27788_10_gram18_run (by decide +kernel)

def box27788_10_gram14 : Tree 12 := .split 0 0x0 4 8 (-68571038580923) box27788_10_gram15 box27788_10_gram18
private theorem box27788_10_gram14_checked : box27788_10_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_10_gram14_run box27788_10_gram14_left_eq box27788_10_gram14_right_eq box27788_10_gram15_checked box27788_10_gram18_checked

def box27788_10_gram8 : Tree 12 := .split 1 0xb487 3 4 (125472224959788) box27788_10_gram9 box27788_10_gram14
private theorem box27788_10_gram8_checked : box27788_10_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_10_gram8_run box27788_10_gram8_left_eq box27788_10_gram8_right_eq box27788_10_gram9_checked box27788_10_gram14_checked

def box27788_10_gram0 : Tree 12 := .split 6 0x321084302130704282714390 4 8 (-108543896761503) box27788_10_gram1 box27788_10_gram8
private theorem box27788_10_gram0_checked : box27788_10_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_10_start = true :=
  Tree.checkToFrom_split_eq box27788_10_gram0_run box27788_10_gram0_left_eq box27788_10_gram0_right_eq box27788_10_gram1_checked box27788_10_gram8_checked

def box27788_10 : CoherenceTree 12 := .box box27788_10_gram0

theorem box27788_10_checked : box27788_10.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27788_10_gram0)
    box27788_10_start_eq box27788_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
