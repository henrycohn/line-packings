module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27788_12_start : Option (Grid 12) := box27788_12_startRows.map Grid.ofRows
private theorem box27788_12_start_eq : (some (angleStart row27788Pattern row27788Cuts (208221114021707, 208590549928640))) = box27788_12_start := by decide +kernel

private def box27788_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_start.bind (run row27788Orientation.signs 5 0x32107042439021303210))).map Grid.toRows)
private def box27788_12_gram0_run0 : Option (Grid 12) := box27788_12_gram0_run0Rows.map Grid.ofRows
private theorem box27788_12_gram0_run0_eq : (box27788_12_start.bind (run row27788Orientation.signs 5 0x32107042439021303210)) = box27788_12_gram0_run0 := by decide +kernel

private theorem box27788_12_gram0_run : box27788_12_start.bind (run row27788Orientation.signs 5 0x32107042439021303210) = box27788_12_gram0_run0 :=
  box27788_12_gram0_run0_eq

private def box27788_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram0_run0 0 0 4 8 (-108765815652202) false).map Grid.toRows)
private def box27788_12_gram0_left : Option (Grid 12) := box27788_12_gram0_leftRows.map Grid.ofRows
private theorem box27788_12_gram0_left_eq : splitChild? row27788Orientation.signs box27788_12_gram0_run0 0 0 4 8 (-108765815652202) false = box27788_12_gram0_left := by decide +kernel

private def box27788_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram0_run0 0 0 4 8 (-108765815652202) true).map Grid.toRows)
private def box27788_12_gram0_right : Option (Grid 12) := box27788_12_gram0_rightRows.map Grid.ofRows
private theorem box27788_12_gram0_right_eq : splitChild? row27788Orientation.signs box27788_12_gram0_run0 0 0 4 8 (-108765815652202) true = box27788_12_gram0_right := by decide +kernel

private def box27788_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram0_left.bind (run row27788Orientation.signs 7 0x92302130b1943240b49891434381))).map Grid.toRows)
private def box27788_12_gram1_run0 : Option (Grid 12) := box27788_12_gram1_run0Rows.map Grid.ofRows
private theorem box27788_12_gram1_run0_eq : (box27788_12_gram0_left.bind (run row27788Orientation.signs 7 0x92302130b1943240b49891434381)) = box27788_12_gram1_run0 := by decide +kernel

private theorem box27788_12_gram1_run : box27788_12_gram0_left.bind (run row27788Orientation.signs 7 0x92302130b1943240b49891434381) = box27788_12_gram1_run0 :=
  box27788_12_gram1_run0_eq

private def box27788_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram1_run0 0 0 3 4 (93890445214336) false).map Grid.toRows)
private def box27788_12_gram1_left : Option (Grid 12) := box27788_12_gram1_leftRows.map Grid.ofRows
private theorem box27788_12_gram1_left_eq : splitChild? row27788Orientation.signs box27788_12_gram1_run0 0 0 3 4 (93890445214336) false = box27788_12_gram1_left := by decide +kernel

private def box27788_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram1_run0 0 0 3 4 (93890445214336) true).map Grid.toRows)
private def box27788_12_gram1_right : Option (Grid 12) := box27788_12_gram1_rightRows.map Grid.ofRows
private theorem box27788_12_gram1_right_eq : splitChild? row27788Orientation.signs box27788_12_gram1_run0 0 0 3 4 (93890445214336) true = box27788_12_gram1_right := by decide +kernel

private def box27788_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram1_left.bind (run row27788Orientation.signs 12 0xb28192402130b19440314390324091439043923140313240))).map Grid.toRows)
private def box27788_12_gram2_run0 : Option (Grid 12) := box27788_12_gram2_run0Rows.map Grid.ofRows
private theorem box27788_12_gram2_run0_eq : (box27788_12_gram1_left.bind (run row27788Orientation.signs 12 0xb28192402130b19440314390324091439043923140313240)) = box27788_12_gram2_run0 := by decide +kernel

private theorem box27788_12_gram2_run : box27788_12_gram1_left.bind (run row27788Orientation.signs 12 0xb28192402130b19440314390324091439043923140313240) = box27788_12_gram2_run0 :=
  box27788_12_gram2_run0_eq

private def box27788_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram2_run0 0 0 4 8 (-143072709526008) false).map Grid.toRows)
private def box27788_12_gram2_left : Option (Grid 12) := box27788_12_gram2_leftRows.map Grid.ofRows
private theorem box27788_12_gram2_left_eq : splitChild? row27788Orientation.signs box27788_12_gram2_run0 0 0 4 8 (-143072709526008) false = box27788_12_gram2_left := by decide +kernel

private def box27788_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram2_run0 0 0 4 8 (-143072709526008) true).map Grid.toRows)
private def box27788_12_gram2_right : Option (Grid 12) := box27788_12_gram2_rightRows.map Grid.ofRows
private theorem box27788_12_gram2_right_eq : splitChild? row27788Orientation.signs box27788_12_gram2_run0 0 0 4 8 (-143072709526008) true = box27788_12_gram2_right := by decide +kernel

private def box27788_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184))).map Grid.toRows)
private def box27788_12_gram3_run0 : Option (Grid 12) := box27788_12_gram3_run0Rows.map Grid.ofRows
private theorem box27788_12_gram3_run0_eq : (box27788_12_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184)) = box27788_12_gram3_run0 := by decide +kernel

private theorem box27788_12_gram3_run : box27788_12_gram2_left.bind (run row27788Orientation.signs 3 0x804343919184) = box27788_12_gram3_run0 :=
  box27788_12_gram3_run0_eq

def box27788_12_gram3 : Tree 12 := .close 3 0x804343919184
private theorem box27788_12_gram3_checked : box27788_12_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_12_gram3_run (by decide +kernel)

private def box27788_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram2_right.bind (run row27788Orientation.signs 7 0xb07192b77094974292b797849742))).map Grid.toRows)
private def box27788_12_gram4_run0 : Option (Grid 12) := box27788_12_gram4_run0Rows.map Grid.ofRows
private theorem box27788_12_gram4_run0_eq : (box27788_12_gram2_right.bind (run row27788Orientation.signs 7 0xb07192b77094974292b797849742)) = box27788_12_gram4_run0 := by decide +kernel

private theorem box27788_12_gram4_run : box27788_12_gram2_right.bind (run row27788Orientation.signs 7 0xb07192b77094974292b797849742) = box27788_12_gram4_run0 :=
  box27788_12_gram4_run0_eq

private def box27788_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram4_run0 0 0 3 4 (73131615537437) false).map Grid.toRows)
private def box27788_12_gram4_left : Option (Grid 12) := box27788_12_gram4_leftRows.map Grid.ofRows
private theorem box27788_12_gram4_left_eq : splitChild? row27788Orientation.signs box27788_12_gram4_run0 0 0 3 4 (73131615537437) false = box27788_12_gram4_left := by decide +kernel

private def box27788_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram4_run0 0 0 3 4 (73131615537437) true).map Grid.toRows)
private def box27788_12_gram4_right : Option (Grid 12) := box27788_12_gram4_rightRows.map Grid.ofRows
private theorem box27788_12_gram4_right_eq : splitChild? row27788Orientation.signs box27788_12_gram4_run0 0 0 3 4 (73131615537437) true = box27788_12_gram4_right := by decide +kernel

private def box27788_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram4_left.bind (run row27788Orientation.signs 20 0xb490b420b29492439043b0727032b281827182314390324021404310b194b0947094409391439043))).map Grid.toRows)
private def box27788_12_gram5_run0 : Option (Grid 12) := box27788_12_gram5_run0Rows.map Grid.ofRows
private theorem box27788_12_gram5_run0_eq : (box27788_12_gram4_left.bind (run row27788Orientation.signs 20 0xb490b420b29492439043b0727032b281827182314390324021404310b194b0947094409391439043)) = box27788_12_gram5_run0 := by decide +kernel

private theorem box27788_12_gram5_run : box27788_12_gram4_left.bind (run row27788Orientation.signs 20 0xb490b420b29492439043b0727032b281827182314390324021404310b194b0947094409391439043) = box27788_12_gram5_run0 :=
  box27788_12_gram5_run0_eq

def box27788_12_gram5 : Tree 12 := .close 20 0xb490b420b29492439043b0727032b281827182314390324021404310b194b0947094409391439043
private theorem box27788_12_gram5_checked : box27788_12_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_12_gram5_run (by decide +kernel)

private def box27788_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram4_right.bind (run row27788Orientation.signs 21 0x40b9b07270424290b42092b7b2947094b243b07297427032b2818271924032402130b394b09440313240))).map Grid.toRows)
private def box27788_12_gram6_run0 : Option (Grid 12) := box27788_12_gram6_run0Rows.map Grid.ofRows
private theorem box27788_12_gram6_run0_eq : (box27788_12_gram4_right.bind (run row27788Orientation.signs 21 0x40b9b07270424290b42092b7b2947094b243b07297427032b2818271924032402130b394b09440313240)) = box27788_12_gram6_run0 := by decide +kernel

private theorem box27788_12_gram6_run : box27788_12_gram4_right.bind (run row27788Orientation.signs 21 0x40b9b07270424290b42092b7b2947094b243b07297427032b2818271924032402130b394b09440313240) = box27788_12_gram6_run0 :=
  box27788_12_gram6_run0_eq

def box27788_12_gram6 : Tree 12 := .close 21 0x40b9b07270424290b42092b7b2947094b243b07297427032b2818271924032402130b394b09440313240
private theorem box27788_12_gram6_checked : box27788_12_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram6_run (by decide +kernel)

def box27788_12_gram4 : Tree 12 := .split 7 0xb07192b77094974292b797849742 3 4 (73131615537437) box27788_12_gram5 box27788_12_gram6
private theorem box27788_12_gram4_checked : box27788_12_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_12_gram4_run box27788_12_gram4_left_eq box27788_12_gram4_right_eq box27788_12_gram5_checked box27788_12_gram6_checked

def box27788_12_gram2 : Tree 12 := .split 12 0xb28192402130b19440314390324091439043923140313240 4 8 (-143072709526008) box27788_12_gram3 box27788_12_gram4
private theorem box27788_12_gram2_checked : box27788_12_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_12_gram2_run box27788_12_gram2_left_eq box27788_12_gram2_right_eq box27788_12_gram3_checked box27788_12_gram4_checked

private def box27788_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram1_right.bind (run row27788Orientation.signs 32 0x40b9b07270424290b42092b7b2947094b0729742b2812130b19892b770949784918482439742b28182719240324084302130b094b083b173984380437342923140313240))).map Grid.toRows)
private def box27788_12_gram7_run0 : Option (Grid 12) := box27788_12_gram7_run0Rows.map Grid.ofRows
private theorem box27788_12_gram7_run0_eq : (box27788_12_gram1_right.bind (run row27788Orientation.signs 32 0x40b9b07270424290b42092b7b2947094b0729742b2812130b19892b770949784918482439742b28182719240324084302130b094b083b173984380437342923140313240)) = box27788_12_gram7_run0 := by decide +kernel

private def box27788_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram7_run0.bind (run row27788Orientation.signs 2 0x40b9b072))).map Grid.toRows)
private def box27788_12_gram7_run32 : Option (Grid 12) := box27788_12_gram7_run32Rows.map Grid.ofRows
private theorem box27788_12_gram7_run32_eq : (box27788_12_gram7_run0.bind (run row27788Orientation.signs 2 0x40b9b072)) = box27788_12_gram7_run32 := by decide +kernel

private theorem box27788_12_gram7_run : box27788_12_gram1_right.bind (run row27788Orientation.signs 34 0x40b9b07270424290b42092b7b2947094b0729742b2812130b19892b770949784918482439742b28182719240324084302130b094b083b173984380437342923140313240) = box27788_12_gram7_run32 :=
  run_from_eq row27788Orientation.signs 32 2 0x40b9b07270424290b42092b7b2947094b0729742b2812130b19892b770949784918482439742b28182719240324084302130b094b083b173984380437342923140313240 box27788_12_gram7_run0_eq (box27788_12_gram7_run32_eq)

def box27788_12_gram7 : Tree 12 := .close 34 0x40b9b07270424290b42092b7b2947094b0729742b2812130b19892b770949784918482439742b28182719240324084302130b094b083b173984380437342923140313240
private theorem box27788_12_gram7_checked : box27788_12_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram7_run (by decide +kernel)

def box27788_12_gram1 : Tree 12 := .split 7 0x92302130b1943240b49891434381 3 4 (93890445214336) box27788_12_gram2 box27788_12_gram7
private theorem box27788_12_gram1_checked : box27788_12_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_12_gram1_run box27788_12_gram1_left_eq box27788_12_gram1_right_eq box27788_12_gram2_checked box27788_12_gram7_checked

private def box27788_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_12_gram8_run0 : Option (Grid 12) := box27788_12_gram8_run0Rows.map Grid.ofRows
private theorem box27788_12_gram8_run0_eq : (box27788_12_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_12_gram8_run0 := by decide +kernel

private theorem box27788_12_gram8_run : box27788_12_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_12_gram8_run0 :=
  box27788_12_gram8_run0_eq

private def box27788_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram8_run0 0 0 3 4 (125346012889817) false).map Grid.toRows)
private def box27788_12_gram8_left : Option (Grid 12) := box27788_12_gram8_leftRows.map Grid.ofRows
private theorem box27788_12_gram8_left_eq : splitChild? row27788Orientation.signs box27788_12_gram8_run0 0 0 3 4 (125346012889817) false = box27788_12_gram8_left := by decide +kernel

private def box27788_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram8_run0 0 0 3 4 (125346012889817) true).map Grid.toRows)
private def box27788_12_gram8_right : Option (Grid 12) := box27788_12_gram8_rightRows.map Grid.ofRows
private theorem box27788_12_gram8_right_eq : splitChild? row27788Orientation.signs box27788_12_gram8_run0 0 0 3 4 (125346012889817) true = box27788_12_gram8_right := by decide +kernel

private def box27788_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27788_12_gram9_run0 : Option (Grid 12) := box27788_12_gram9_run0Rows.map Grid.ofRows
private theorem box27788_12_gram9_run0_eq : (box27788_12_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240)) = box27788_12_gram9_run0 := by decide +kernel

private theorem box27788_12_gram9_run : box27788_12_gram8_left.bind (run row27788Orientation.signs 4 0x9230213091433240) = box27788_12_gram9_run0 :=
  box27788_12_gram9_run0_eq

private def box27788_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram9_run0 0 0 4 8 (-69709216578985) false).map Grid.toRows)
private def box27788_12_gram9_left : Option (Grid 12) := box27788_12_gram9_leftRows.map Grid.ofRows
private theorem box27788_12_gram9_left_eq : splitChild? row27788Orientation.signs box27788_12_gram9_run0 0 0 4 8 (-69709216578985) false = box27788_12_gram9_left := by decide +kernel

private def box27788_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram9_run0 0 0 4 8 (-69709216578985) true).map Grid.toRows)
private def box27788_12_gram9_right : Option (Grid 12) := box27788_12_gram9_rightRows.map Grid.ofRows
private theorem box27788_12_gram9_right_eq : splitChild? row27788Orientation.signs box27788_12_gram9_run0 0 0 4 8 (-69709216578985) true = box27788_12_gram9_right := by decide +kernel

private def box27788_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274))).map Grid.toRows)
private def box27788_12_gram10_run0 : Option (Grid 12) := box27788_12_gram10_run0Rows.map Grid.ofRows
private theorem box27788_12_gram10_run0_eq : (box27788_12_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274)) = box27788_12_gram10_run0 := by decide +kernel

private theorem box27788_12_gram10_run : box27788_12_gram9_left.bind (run row27788Orientation.signs 6 0xba74a287a7849784b2848274) = box27788_12_gram10_run0 :=
  box27788_12_gram10_run0_eq

private def box27788_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram10_run0 0 0 3 4 (87594115504502) false).map Grid.toRows)
private def box27788_12_gram10_left : Option (Grid 12) := box27788_12_gram10_leftRows.map Grid.ofRows
private theorem box27788_12_gram10_left_eq : splitChild? row27788Orientation.signs box27788_12_gram10_run0 0 0 3 4 (87594115504502) false = box27788_12_gram10_left := by decide +kernel

private def box27788_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram10_run0 0 0 3 4 (87594115504502) true).map Grid.toRows)
private def box27788_12_gram10_right : Option (Grid 12) := box27788_12_gram10_rightRows.map Grid.ofRows
private theorem box27788_12_gram10_right_eq : splitChild? row27788Orientation.signs box27788_12_gram10_run0 0 0 3 4 (87594115504502) true = box27788_12_gram10_right := by decide +kernel

private def box27788_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram10_left.bind (run row27788Orientation.signs 32 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390924092b7b294974240314390b2a992b7904397424390924040939243904392313240))).map Grid.toRows)
private def box27788_12_gram11_run0 : Option (Grid 12) := box27788_12_gram11_run0Rows.map Grid.ofRows
private theorem box27788_12_gram11_run0_eq : (box27788_12_gram10_left.bind (run row27788Orientation.signs 32 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390924092b7b294974240314390b2a992b7904397424390924040939243904392313240)) = box27788_12_gram11_run0 := by decide +kernel

private def box27788_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram11_run0.bind (run row27788Orientation.signs 18 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7))).map Grid.toRows)
private def box27788_12_gram11_run32 : Option (Grid 12) := box27788_12_gram11_run32Rows.map Grid.ofRows
private theorem box27788_12_gram11_run32_eq : (box27788_12_gram11_run0.bind (run row27788Orientation.signs 18 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7)) = box27788_12_gram11_run32 := by decide +kernel

private theorem box27788_12_gram11_run : box27788_12_gram10_left.bind (run row27788Orientation.signs 50 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390924092b7b294974240314390b2a992b7904397424390924040939243904392313240) = box27788_12_gram11_run32 :=
  run_from_eq row27788Orientation.signs 32 18 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390924092b7b294974240314390b2a992b7904397424390924040939243904392313240 box27788_12_gram11_run0_eq (box27788_12_gram11_run32_eq)

def box27788_12_gram11 : Tree 12 := .close 50 0x431040b9b072b420b294b094b42092b7b294b0947094b420b294b094b0729742b42092b7b294b0947094b072974240314390924092b7b29470949043974240314390924092b7b294974240314390b2a992b7904397424390924040939243904392313240
private theorem box27788_12_gram11_checked : box27788_12_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_12_gram11_run (by decide +kernel)

private def box27788_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram10_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b094b07292b7b29470949742b2a992b79742924092314031))).map Grid.toRows)
private def box27788_12_gram12_run0 : Option (Grid 12) := box27788_12_gram12_run0Rows.map Grid.ofRows
private theorem box27788_12_gram12_run0_eq : (box27788_12_gram10_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b094b07292b7b29470949742b2a992b79742924092314031)) = box27788_12_gram12_run0 := by decide +kernel

private theorem box27788_12_gram12_run : box27788_12_gram10_right.bind (run row27788Orientation.signs 16 0x94b0b490b420b294b094b07292b7b29470949742b2a992b79742924092314031) = box27788_12_gram12_run0 :=
  box27788_12_gram12_run0_eq

def box27788_12_gram12 : Tree 12 := .close 16 0x94b0b490b420b294b094b07292b7b29470949742b2a992b79742924092314031
private theorem box27788_12_gram12_checked : box27788_12_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram12_run (by decide +kernel)

def box27788_12_gram10 : Tree 12 := .split 6 0xba74a287a7849784b2848274 3 4 (87594115504502) box27788_12_gram11 box27788_12_gram12
private theorem box27788_12_gram10_checked : box27788_12_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_12_gram10_run box27788_12_gram10_left_eq box27788_12_gram10_right_eq box27788_12_gram11_checked box27788_12_gram12_checked

private def box27788_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_12_gram13_run0 : Option (Grid 12) := box27788_12_gram13_run0Rows.map Grid.ofRows
private theorem box27788_12_gram13_run0_eq : (box27788_12_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_12_gram13_run0 := by decide +kernel

private theorem box27788_12_gram13_run : box27788_12_gram9_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_12_gram13_run0 :=
  box27788_12_gram13_run0_eq

def box27788_12_gram13 : Tree 12 := .close 2 0xa487a784
private theorem box27788_12_gram13_checked : box27788_12_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram13_run (by decide +kernel)

def box27788_12_gram9 : Tree 12 := .split 4 0x9230213091433240 4 8 (-69709216578985) box27788_12_gram10 box27788_12_gram13
private theorem box27788_12_gram9_checked : box27788_12_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_12_gram9_run box27788_12_gram9_left_eq box27788_12_gram9_right_eq box27788_12_gram10_checked box27788_12_gram13_checked

private def box27788_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram8_right.bind (run row27788Orientation.signs 1 0xb473))).map Grid.toRows)
private def box27788_12_gram14_run0 : Option (Grid 12) := box27788_12_gram14_run0Rows.map Grid.ofRows
private theorem box27788_12_gram14_run0_eq : (box27788_12_gram8_right.bind (run row27788Orientation.signs 1 0xb473)) = box27788_12_gram14_run0 := by decide +kernel

private theorem box27788_12_gram14_run : box27788_12_gram8_right.bind (run row27788Orientation.signs 1 0xb473) = box27788_12_gram14_run0 :=
  box27788_12_gram14_run0_eq

private def box27788_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram14_run0 0 0 4 8 (-69709216578985) false).map Grid.toRows)
private def box27788_12_gram14_left : Option (Grid 12) := box27788_12_gram14_leftRows.map Grid.ofRows
private theorem box27788_12_gram14_left_eq : splitChild? row27788Orientation.signs box27788_12_gram14_run0 0 0 4 8 (-69709216578985) false = box27788_12_gram14_left := by decide +kernel

private def box27788_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram14_run0 0 0 4 8 (-69709216578985) true).map Grid.toRows)
private def box27788_12_gram14_right : Option (Grid 12) := box27788_12_gram14_rightRows.map Grid.ofRows
private theorem box27788_12_gram14_right_eq : splitChild? row27788Orientation.signs box27788_12_gram14_run0 0 0 4 8 (-69709216578985) true = box27788_12_gram14_right := by decide +kernel

private def box27788_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram14_left.bind (run row27788Orientation.signs 7 0xb0414031b394b194b28491434381))).map Grid.toRows)
private def box27788_12_gram15_run0 : Option (Grid 12) := box27788_12_gram15_run0Rows.map Grid.ofRows
private theorem box27788_12_gram15_run0_eq : (box27788_12_gram14_left.bind (run row27788Orientation.signs 7 0xb0414031b394b194b28491434381)) = box27788_12_gram15_run0 := by decide +kernel

private theorem box27788_12_gram15_run : box27788_12_gram14_left.bind (run row27788Orientation.signs 7 0xb0414031b394b194b28491434381) = box27788_12_gram15_run0 :=
  box27788_12_gram15_run0_eq

private def box27788_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram15_run0 0 0 3 4 (148384713501687) false).map Grid.toRows)
private def box27788_12_gram15_left : Option (Grid 12) := box27788_12_gram15_leftRows.map Grid.ofRows
private theorem box27788_12_gram15_left_eq : splitChild? row27788Orientation.signs box27788_12_gram15_run0 0 0 3 4 (148384713501687) false = box27788_12_gram15_left := by decide +kernel

private def box27788_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_12_gram15_run0 0 0 3 4 (148384713501687) true).map Grid.toRows)
private def box27788_12_gram15_right : Option (Grid 12) := box27788_12_gram15_rightRows.map Grid.ofRows
private theorem box27788_12_gram15_right_eq : splitChild? row27788Orientation.signs box27788_12_gram15_run0 0 0 3 4 (148384713501687) true = box27788_12_gram15_right := by decide +kernel

private def box27788_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram15_left.bind (run row27788Orientation.signs 26 0xb0727042b28142317031b821b280824084302130b194b094827482734273b173b2439143214390438043b0727342703240313240))).map Grid.toRows)
private def box27788_12_gram16_run0 : Option (Grid 12) := box27788_12_gram16_run0Rows.map Grid.ofRows
private theorem box27788_12_gram16_run0_eq : (box27788_12_gram15_left.bind (run row27788Orientation.signs 26 0xb0727042b28142317031b821b280824084302130b194b094827482734273b173b2439143214390438043b0727342703240313240)) = box27788_12_gram16_run0 := by decide +kernel

private theorem box27788_12_gram16_run : box27788_12_gram15_left.bind (run row27788Orientation.signs 26 0xb0727042b28142317031b821b280824084302130b194b094827482734273b173b2439143214390438043b0727342703240313240) = box27788_12_gram16_run0 :=
  box27788_12_gram16_run0_eq

def box27788_12_gram16 : Tree 12 := .close 26 0xb0727042b28142317031b821b280824084302130b194b094827482734273b173b2439143214390438043b0727342703240313240
private theorem box27788_12_gram16_checked : box27788_12_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27788_12_gram16_run (by decide +kernel)

private def box27788_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram15_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_12_gram17_run0 : Option (Grid 12) := box27788_12_gram17_run0Rows.map Grid.ofRows
private theorem box27788_12_gram17_run0_eq : (box27788_12_gram15_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_12_gram17_run0 := by decide +kernel

private theorem box27788_12_gram17_run : box27788_12_gram15_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_12_gram17_run0 :=
  box27788_12_gram17_run0_eq

def box27788_12_gram17 : Tree 12 := .close 1 0x8043
private theorem box27788_12_gram17_checked : box27788_12_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram17_run (by decide +kernel)

def box27788_12_gram15 : Tree 12 := .split 7 0xb0414031b394b194b28491434381 3 4 (148384713501687) box27788_12_gram16 box27788_12_gram17
private theorem box27788_12_gram15_checked : box27788_12_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27788_12_gram15_run box27788_12_gram15_left_eq box27788_12_gram15_right_eq box27788_12_gram16_checked box27788_12_gram17_checked

private def box27788_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_12_gram14_right.bind (run row27788Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27788_12_gram18_run0 : Option (Grid 12) := box27788_12_gram18_run0Rows.map Grid.ofRows
private theorem box27788_12_gram18_run0_eq : (box27788_12_gram14_right.bind (run row27788Orientation.signs 2 0xa487a784)) = box27788_12_gram18_run0 := by decide +kernel

private theorem box27788_12_gram18_run : box27788_12_gram14_right.bind (run row27788Orientation.signs 2 0xa487a784) = box27788_12_gram18_run0 :=
  box27788_12_gram18_run0_eq

def box27788_12_gram18 : Tree 12 := .close 2 0xa487a784
private theorem box27788_12_gram18_checked : box27788_12_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27788_12_gram18_run (by decide +kernel)

def box27788_12_gram14 : Tree 12 := .split 1 0xb473 4 8 (-69709216578985) box27788_12_gram15 box27788_12_gram18
private theorem box27788_12_gram14_checked : box27788_12_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_12_gram14_run box27788_12_gram14_left_eq box27788_12_gram14_right_eq box27788_12_gram15_checked box27788_12_gram18_checked

def box27788_12_gram8 : Tree 12 := .split 1 0xb487 3 4 (125346012889817) box27788_12_gram9 box27788_12_gram14
private theorem box27788_12_gram8_checked : box27788_12_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_12_gram8_run box27788_12_gram8_left_eq box27788_12_gram8_right_eq box27788_12_gram9_checked box27788_12_gram14_checked

def box27788_12_gram0 : Tree 12 := .split 5 0x32107042439021303210 4 8 (-108765815652202) box27788_12_gram1 box27788_12_gram8
private theorem box27788_12_gram0_checked : box27788_12_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_12_start = true :=
  Tree.checkToFrom_split_eq box27788_12_gram0_run box27788_12_gram0_left_eq box27788_12_gram0_right_eq box27788_12_gram1_checked box27788_12_gram8_checked

def box27788_12 : CoherenceTree 12 := .box box27788_12_gram0

theorem box27788_12_checked : box27788_12.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27788_12_gram0)
    box27788_12_start_eq box27788_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
