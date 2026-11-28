module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11104_3_start : Option (Grid 12) := box11104_3_startRows.map Grid.ofRows
private theorem box11104_3_start_eq : (some (angleStart row11104Pattern row11104Cuts (204896190859312, 205265626766245))) = box11104_3_start := by decide +kernel

private def box11104_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9))).map Grid.toRows)
private def box11104_3_gram0_run0 : Option (Grid 12) := box11104_3_gram0_run0Rows.map Grid.ofRows
private theorem box11104_3_gram0_run0_eq : (box11104_3_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9)) = box11104_3_gram0_run0 := by decide +kernel

private theorem box11104_3_gram0_run : box11104_3_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9) = box11104_3_gram0_run0 :=
  box11104_3_gram0_run0_eq

private def box11104_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box11104_3_gram0_left : Option (Grid 12) := box11104_3_gram0_leftRows.map Grid.ofRows
private theorem box11104_3_gram0_left_eq : splitChild? row11104Orientation.signs box11104_3_gram0_run0 0 0 3 6 (111046945961443) false = box11104_3_gram0_left := by decide +kernel

private def box11104_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box11104_3_gram0_right : Option (Grid 12) := box11104_3_gram0_rightRows.map Grid.ofRows
private theorem box11104_3_gram0_right_eq : splitChild? row11104Orientation.signs box11104_3_gram0_run0 0 0 3 6 (111046945961443) true = box11104_3_gram0_right := by decide +kernel

private theorem box11104_3_gram1_run : box11104_3_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_3_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_3_gram0_left

private def box11104_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram0_left 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11104_3_gram1_left : Option (Grid 12) := box11104_3_gram1_leftRows.map Grid.ofRows
private theorem box11104_3_gram1_left_eq : splitChild? row11104Orientation.signs box11104_3_gram0_left 0 0 3 4 (100172743658291) false = box11104_3_gram1_left := by decide +kernel

private def box11104_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram0_left 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11104_3_gram1_right : Option (Grid 12) := box11104_3_gram1_rightRows.map Grid.ofRows
private theorem box11104_3_gram1_right_eq : splitChild? row11104Orientation.signs box11104_3_gram0_left 0 0 3 4 (100172743658291) true = box11104_3_gram1_right := by decide +kernel

private theorem box11104_3_gram2_run : box11104_3_gram1_left.bind (run row11104Orientation.signs 0 0x0) = box11104_3_gram1_left :=
  run_from_zero row11104Orientation.signs 0 box11104_3_gram1_left

private def box11104_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram1_left 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box11104_3_gram2_left : Option (Grid 12) := box11104_3_gram2_leftRows.map Grid.ofRows
private theorem box11104_3_gram2_left_eq : splitChild? row11104Orientation.signs box11104_3_gram1_left 0 0 3 6 (63937605559042) false = box11104_3_gram2_left := by decide +kernel

private def box11104_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram1_left 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box11104_3_gram2_right : Option (Grid 12) := box11104_3_gram2_rightRows.map Grid.ofRows
private theorem box11104_3_gram2_right_eq : splitChild? row11104Orientation.signs box11104_3_gram1_left 0 0 3 6 (63937605559042) true = box11104_3_gram2_right := by decide +kernel

private def box11104_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram2_left.bind (run row11104Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11104_3_gram3_run0 : Option (Grid 12) := box11104_3_gram3_run0Rows.map Grid.ofRows
private theorem box11104_3_gram3_run0_eq : (box11104_3_gram2_left.bind (run row11104Orientation.signs 2 0x70636031)) = box11104_3_gram3_run0 := by decide +kernel

private theorem box11104_3_gram3_run : box11104_3_gram2_left.bind (run row11104Orientation.signs 2 0x70636031) = box11104_3_gram3_run0 :=
  box11104_3_gram3_run0_eq

private def box11104_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram3_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11104_3_gram3_left : Option (Grid 12) := box11104_3_gram3_leftRows.map Grid.ofRows
private theorem box11104_3_gram3_left_eq : splitChild? row11104Orientation.signs box11104_3_gram3_run0 0 0 3 4 (58500504407466) false = box11104_3_gram3_left := by decide +kernel

private def box11104_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram3_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11104_3_gram3_right : Option (Grid 12) := box11104_3_gram3_rightRows.map Grid.ofRows
private theorem box11104_3_gram3_right_eq : splitChild? row11104Orientation.signs box11104_3_gram3_run0 0 0 3 4 (58500504407466) true = box11104_3_gram3_right := by decide +kernel

private def box11104_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031))).map Grid.toRows)
private def box11104_3_gram4_run0 : Option (Grid 12) := box11104_3_gram4_run0Rows.map Grid.ofRows
private theorem box11104_3_gram4_run0_eq : (box11104_3_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031)) = box11104_3_gram4_run0 := by decide +kernel

private theorem box11104_3_gram4_run : box11104_3_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031) = box11104_3_gram4_run0 :=
  box11104_3_gram4_run0_eq

private def box11104_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram4_run0 0 0 3 6 (40382935357842) false).map Grid.toRows)
private def box11104_3_gram4_left : Option (Grid 12) := box11104_3_gram4_leftRows.map Grid.ofRows
private theorem box11104_3_gram4_left_eq : splitChild? row11104Orientation.signs box11104_3_gram4_run0 0 0 3 6 (40382935357842) false = box11104_3_gram4_left := by decide +kernel

private def box11104_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram4_run0 0 0 3 6 (40382935357842) true).map Grid.toRows)
private def box11104_3_gram4_right : Option (Grid 12) := box11104_3_gram4_rightRows.map Grid.ofRows
private theorem box11104_3_gram4_right_eq : splitChild? row11104Orientation.signs box11104_3_gram4_run0 0 0 3 6 (40382935357842) true = box11104_3_gram4_right := by decide +kernel

private def box11104_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram4_left.bind (run row11104Orientation.signs 23 0x42a5a271726121303210a15454637263216365322130321054965163216365322130321071632163213032102163))).map Grid.toRows)
private def box11104_3_gram5_run0 : Option (Grid 12) := box11104_3_gram5_run0Rows.map Grid.ofRows
private theorem box11104_3_gram5_run0_eq : (box11104_3_gram4_left.bind (run row11104Orientation.signs 23 0x42a5a271726121303210a15454637263216365322130321054965163216365322130321071632163213032102163)) = box11104_3_gram5_run0 := by decide +kernel

private theorem box11104_3_gram5_run : box11104_3_gram4_left.bind (run row11104Orientation.signs 23 0x42a5a271726121303210a15454637263216365322130321054965163216365322130321071632163213032102163) = box11104_3_gram5_run0 :=
  box11104_3_gram5_run0_eq

def box11104_3_gram5 : Tree 12 := .close 23 0x42a5a271726121303210a15454637263216365322130321054965163216365322130321071632163213032102163
private theorem box11104_3_gram5_checked : box11104_3_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11104_3_gram5_run (by decide +kernel)

private def box11104_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram4_right.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_3_gram6_run0 : Option (Grid 12) := box11104_3_gram6_run0Rows.map Grid.ofRows
private theorem box11104_3_gram6_run0_eq : (box11104_3_gram4_right.bind (run row11104Orientation.signs 1 0x7263)) = box11104_3_gram6_run0 := by decide +kernel

private theorem box11104_3_gram6_run : box11104_3_gram4_right.bind (run row11104Orientation.signs 1 0x7263) = box11104_3_gram6_run0 :=
  box11104_3_gram6_run0_eq

private def box11104_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram6_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11104_3_gram6_left : Option (Grid 12) := box11104_3_gram6_leftRows.map Grid.ofRows
private theorem box11104_3_gram6_left_eq : splitChild? row11104Orientation.signs box11104_3_gram6_run0 0 0 3 4 (37664384782054) false = box11104_3_gram6_left := by decide +kernel

private def box11104_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram6_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11104_3_gram6_right : Option (Grid 12) := box11104_3_gram6_rightRows.map Grid.ofRows
private theorem box11104_3_gram6_right_eq : splitChild? row11104Orientation.signs box11104_3_gram6_run0 0 0 3 4 (37664384782054) true = box11104_3_gram6_right := by decide +kernel

private def box11104_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram6_left.bind (run row11104Orientation.signs 19 0x7561324042636532324074304263516370634063756265326031324054834263654361434031))).map Grid.toRows)
private def box11104_3_gram7_run0 : Option (Grid 12) := box11104_3_gram7_run0Rows.map Grid.ofRows
private theorem box11104_3_gram7_run0_eq : (box11104_3_gram6_left.bind (run row11104Orientation.signs 19 0x7561324042636532324074304263516370634063756265326031324054834263654361434031)) = box11104_3_gram7_run0 := by decide +kernel

private theorem box11104_3_gram7_run : box11104_3_gram6_left.bind (run row11104Orientation.signs 19 0x7561324042636532324074304263516370634063756265326031324054834263654361434031) = box11104_3_gram7_run0 :=
  box11104_3_gram7_run0_eq

private def box11104_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram7_run0 0 0 3 6 (52160270458442) false).map Grid.toRows)
private def box11104_3_gram7_left : Option (Grid 12) := box11104_3_gram7_leftRows.map Grid.ofRows
private theorem box11104_3_gram7_left_eq : splitChild? row11104Orientation.signs box11104_3_gram7_run0 0 0 3 6 (52160270458442) false = box11104_3_gram7_left := by decide +kernel

private def box11104_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram7_run0 0 0 3 6 (52160270458442) true).map Grid.toRows)
private def box11104_3_gram7_right : Option (Grid 12) := box11104_3_gram7_rightRows.map Grid.ofRows
private theorem box11104_3_gram7_right_eq : splitChild? row11104Orientation.signs box11104_3_gram7_run0 0 0 3 6 (52160270458442) true = box11104_3_gram7_right := by decide +kernel

private def box11104_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram7_left.bind (run row11104Orientation.signs 12 0xa7647463a653653232407430a3b7b397a394936442634063))).map Grid.toRows)
private def box11104_3_gram8_run0 : Option (Grid 12) := box11104_3_gram8_run0Rows.map Grid.ofRows
private theorem box11104_3_gram8_run0_eq : (box11104_3_gram7_left.bind (run row11104Orientation.signs 12 0xa7647463a653653232407430a3b7b397a394936442634063)) = box11104_3_gram8_run0 := by decide +kernel

private theorem box11104_3_gram8_run : box11104_3_gram7_left.bind (run row11104Orientation.signs 12 0xa7647463a653653232407430a3b7b397a394936442634063) = box11104_3_gram8_run0 :=
  box11104_3_gram8_run0_eq

def box11104_3_gram8 : Tree 12 := .close 12 0xa7647463a653653232407430a3b7b397a394936442634063
private theorem box11104_3_gram8_checked : box11104_3_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11104_3_gram8_run (by decide +kernel)

private def box11104_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram7_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532))).map Grid.toRows)
private def box11104_3_gram9_run0 : Option (Grid 12) := box11104_3_gram9_run0Rows.map Grid.ofRows
private theorem box11104_3_gram9_run0_eq : (box11104_3_gram7_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532)) = box11104_3_gram9_run0 := by decide +kernel

private theorem box11104_3_gram9_run : box11104_3_gram7_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532) = box11104_3_gram9_run0 :=
  box11104_3_gram9_run0_eq

def box11104_3_gram9 : Tree 12 := .close 7 0x637575a4a7647563746354636532
private theorem box11104_3_gram9_checked : box11104_3_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram9_run (by decide +kernel)

def box11104_3_gram7 : Tree 12 := .split 19 0x7561324042636532324074304263516370634063756265326031324054834263654361434031 3 6 (52160270458442) box11104_3_gram8 box11104_3_gram9
private theorem box11104_3_gram7_checked : box11104_3_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram7_run box11104_3_gram7_left_eq box11104_3_gram7_right_eq box11104_3_gram8_checked box11104_3_gram9_checked

private def box11104_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram6_right.bind (run row11104Orientation.signs 8 0xa7647463a653653232407430a3414031))).map Grid.toRows)
private def box11104_3_gram10_run0 : Option (Grid 12) := box11104_3_gram10_run0Rows.map Grid.ofRows
private theorem box11104_3_gram10_run0_eq : (box11104_3_gram6_right.bind (run row11104Orientation.signs 8 0xa7647463a653653232407430a3414031)) = box11104_3_gram10_run0 := by decide +kernel

private theorem box11104_3_gram10_run : box11104_3_gram6_right.bind (run row11104Orientation.signs 8 0xa7647463a653653232407430a3414031) = box11104_3_gram10_run0 :=
  box11104_3_gram10_run0_eq

def box11104_3_gram10 : Tree 12 := .close 8 0xa7647463a653653232407430a3414031
private theorem box11104_3_gram10_checked : box11104_3_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram10_run (by decide +kernel)

def box11104_3_gram6 : Tree 12 := .split 1 0x7263 3 4 (37664384782054) box11104_3_gram7 box11104_3_gram10
private theorem box11104_3_gram6_checked : box11104_3_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_3_gram6_run box11104_3_gram6_left_eq box11104_3_gram6_right_eq box11104_3_gram7_checked box11104_3_gram10_checked

def box11104_3_gram4 : Tree 12 := .split 3 0x324021404031 3 6 (40382935357842) box11104_3_gram5 box11104_3_gram6
private theorem box11104_3_gram4_checked : box11104_3_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram4_run box11104_3_gram4_left_eq box11104_3_gram4_right_eq box11104_3_gram5_checked box11104_3_gram6_checked

private def box11104_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram3_right.bind (run row11104Orientation.signs 30 0x704374a274a042a07430a72070a9a09772a3a2539062a342a04292a7a2537261a3402130a097a265a65390436532603232409364a341a04190414031))).map Grid.toRows)
private def box11104_3_gram11_run0 : Option (Grid 12) := box11104_3_gram11_run0Rows.map Grid.ofRows
private theorem box11104_3_gram11_run0_eq : (box11104_3_gram3_right.bind (run row11104Orientation.signs 30 0x704374a274a042a07430a72070a9a09772a3a2539062a342a04292a7a2537261a3402130a097a265a65390436532603232409364a341a04190414031)) = box11104_3_gram11_run0 := by decide +kernel

private theorem box11104_3_gram11_run : box11104_3_gram3_right.bind (run row11104Orientation.signs 30 0x704374a274a042a07430a72070a9a09772a3a2539062a342a04292a7a2537261a3402130a097a265a65390436532603232409364a341a04190414031) = box11104_3_gram11_run0 :=
  box11104_3_gram11_run0_eq

def box11104_3_gram11 : Tree 12 := .close 30 0x704374a274a042a07430a72070a9a09772a3a2539062a342a04292a7a2537261a3402130a097a265a65390436532603232409364a341a04190414031
private theorem box11104_3_gram11_checked : box11104_3_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram11_run (by decide +kernel)

def box11104_3_gram3 : Tree 12 := .split 2 0x70636031 3 4 (58500504407466) box11104_3_gram4 box11104_3_gram11
private theorem box11104_3_gram3_checked : box11104_3_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram3_run box11104_3_gram3_left_eq box11104_3_gram3_right_eq box11104_3_gram4_checked box11104_3_gram11_checked

private theorem box11104_3_gram12_run : box11104_3_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_3_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_3_gram2_right

private def box11104_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram2_right 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11104_3_gram12_left : Option (Grid 12) := box11104_3_gram12_leftRows.map Grid.ofRows
private theorem box11104_3_gram12_left_eq : splitChild? row11104Orientation.signs box11104_3_gram2_right 0 0 3 4 (58500504407466) false = box11104_3_gram12_left := by decide +kernel

private def box11104_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram2_right 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11104_3_gram12_right : Option (Grid 12) := box11104_3_gram12_rightRows.map Grid.ofRows
private theorem box11104_3_gram12_right_eq : splitChild? row11104Orientation.signs box11104_3_gram2_right 0 0 3 4 (58500504407466) true = box11104_3_gram12_right := by decide +kernel

private def box11104_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram12_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_3_gram13_run0 : Option (Grid 12) := box11104_3_gram13_run0Rows.map Grid.ofRows
private theorem box11104_3_gram13_run0_eq : (box11104_3_gram12_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_3_gram13_run0 := by decide +kernel

private theorem box11104_3_gram13_run : box11104_3_gram12_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_3_gram13_run0 :=
  box11104_3_gram13_run0_eq

private def box11104_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram13_run0 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box11104_3_gram13_left : Option (Grid 12) := box11104_3_gram13_leftRows.map Grid.ofRows
private theorem box11104_3_gram13_left_eq : splitChild? row11104Orientation.signs box11104_3_gram13_run0 0 0 3 6 (87492275760242) false = box11104_3_gram13_left := by decide +kernel

private def box11104_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram13_run0 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box11104_3_gram13_right : Option (Grid 12) := box11104_3_gram13_rightRows.map Grid.ofRows
private theorem box11104_3_gram13_right_eq : splitChild? row11104Orientation.signs box11104_3_gram13_run0 0 0 3 6 (87492275760242) true = box11104_3_gram13_right := by decide +kernel

private def box11104_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram13_left.bind (run row11104Orientation.signs 2 0x93647263))).map Grid.toRows)
private def box11104_3_gram14_run0 : Option (Grid 12) := box11104_3_gram14_run0Rows.map Grid.ofRows
private theorem box11104_3_gram14_run0_eq : (box11104_3_gram13_left.bind (run row11104Orientation.signs 2 0x93647263)) = box11104_3_gram14_run0 := by decide +kernel

private theorem box11104_3_gram14_run : box11104_3_gram13_left.bind (run row11104Orientation.signs 2 0x93647263) = box11104_3_gram14_run0 :=
  box11104_3_gram14_run0_eq

private def box11104_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram14_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11104_3_gram14_left : Option (Grid 12) := box11104_3_gram14_leftRows.map Grid.ofRows
private theorem box11104_3_gram14_left_eq : splitChild? row11104Orientation.signs box11104_3_gram14_run0 0 0 3 4 (37664384782054) false = box11104_3_gram14_left := by decide +kernel

private def box11104_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram14_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11104_3_gram14_right : Option (Grid 12) := box11104_3_gram14_rightRows.map Grid.ofRows
private theorem box11104_3_gram14_right_eq : splitChild? row11104Orientation.signs box11104_3_gram14_run0 0 0 3 4 (37664384782054) true = box11104_3_gram14_right := by decide +kernel

private def box11104_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram14_left.bind (run row11104Orientation.signs 11 0x743261947263914375626532324093646543a3414031))).map Grid.toRows)
private def box11104_3_gram15_run0 : Option (Grid 12) := box11104_3_gram15_run0Rows.map Grid.ofRows
private theorem box11104_3_gram15_run0_eq : (box11104_3_gram14_left.bind (run row11104Orientation.signs 11 0x743261947263914375626532324093646543a3414031)) = box11104_3_gram15_run0 := by decide +kernel

private theorem box11104_3_gram15_run : box11104_3_gram14_left.bind (run row11104Orientation.signs 11 0x743261947263914375626532324093646543a3414031) = box11104_3_gram15_run0 :=
  box11104_3_gram15_run0_eq

private def box11104_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram15_run0 0 0 3 6 (75714940659642) false).map Grid.toRows)
private def box11104_3_gram15_left : Option (Grid 12) := box11104_3_gram15_leftRows.map Grid.ofRows
private theorem box11104_3_gram15_left_eq : splitChild? row11104Orientation.signs box11104_3_gram15_run0 0 0 3 6 (75714940659642) false = box11104_3_gram15_left := by decide +kernel

private def box11104_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram15_run0 0 0 3 6 (75714940659642) true).map Grid.toRows)
private def box11104_3_gram15_right : Option (Grid 12) := box11104_3_gram15_rightRows.map Grid.ofRows
private theorem box11104_3_gram15_right_eq : splitChild? row11104Orientation.signs box11104_3_gram15_run0 0 0 3 6 (75714940659642) true = box11104_3_gram15_right := by decide +kernel

private def box11104_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram15_left.bind (run row11104Orientation.signs 32 0x50424051503154bab4a751a7b5975376a17575a451a4b584a764b48375637463546342639543506265327561603132607430b397a1975463716351637063614360436031))).map Grid.toRows)
private def box11104_3_gram16_run0 : Option (Grid 12) := box11104_3_gram16_run0Rows.map Grid.ofRows
private theorem box11104_3_gram16_run0_eq : (box11104_3_gram15_left.bind (run row11104Orientation.signs 32 0x50424051503154bab4a751a7b5975376a17575a451a4b584a764b48375637463546342639543506265327561603132607430b397a1975463716351637063614360436031)) = box11104_3_gram16_run0 := by decide +kernel

private def box11104_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram16_run0.bind (run row11104Orientation.signs 2 0x50424051))).map Grid.toRows)
private def box11104_3_gram16_run32 : Option (Grid 12) := box11104_3_gram16_run32Rows.map Grid.ofRows
private theorem box11104_3_gram16_run32_eq : (box11104_3_gram16_run0.bind (run row11104Orientation.signs 2 0x50424051)) = box11104_3_gram16_run32 := by decide +kernel

private theorem box11104_3_gram16_run : box11104_3_gram15_left.bind (run row11104Orientation.signs 34 0x50424051503154bab4a751a7b5975376a17575a451a4b584a764b48375637463546342639543506265327561603132607430b397a1975463716351637063614360436031) = box11104_3_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x50424051503154bab4a751a7b5975376a17575a451a4b584a764b48375637463546342639543506265327561603132607430b397a1975463716351637063614360436031 box11104_3_gram16_run0_eq (box11104_3_gram16_run32_eq)

def box11104_3_gram16 : Tree 12 := .close 34 0x50424051503154bab4a751a7b5975376a17575a451a4b584a764b48375637463546342639543506265327561603132607430b397a1975463716351637063614360436031
private theorem box11104_3_gram16_checked : box11104_3_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_3_gram16_run (by decide +kernel)

private def box11104_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram15_right.bind (run row11104Orientation.signs 14 0x75a454a375637561a361a376a176a674a76474635463716351636532))).map Grid.toRows)
private def box11104_3_gram17_run0 : Option (Grid 12) := box11104_3_gram17_run0Rows.map Grid.ofRows
private theorem box11104_3_gram17_run0_eq : (box11104_3_gram15_right.bind (run row11104Orientation.signs 14 0x75a454a375637561a361a376a176a674a76474635463716351636532)) = box11104_3_gram17_run0 := by decide +kernel

private theorem box11104_3_gram17_run : box11104_3_gram15_right.bind (run row11104Orientation.signs 14 0x75a454a375637561a361a376a176a674a76474635463716351636532) = box11104_3_gram17_run0 :=
  box11104_3_gram17_run0_eq

def box11104_3_gram17 : Tree 12 := .close 14 0x75a454a375637561a361a376a176a674a76474635463716351636532
private theorem box11104_3_gram17_checked : box11104_3_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram17_run (by decide +kernel)

def box11104_3_gram15 : Tree 12 := .split 11 0x743261947263914375626532324093646543a3414031 3 6 (75714940659642) box11104_3_gram16 box11104_3_gram17
private theorem box11104_3_gram15_checked : box11104_3_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram15_run box11104_3_gram15_left_eq box11104_3_gram15_right_eq box11104_3_gram16_checked box11104_3_gram17_checked

private def box11104_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram14_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031))).map Grid.toRows)
private def box11104_3_gram18_run0 : Option (Grid 12) := box11104_3_gram18_run0Rows.map Grid.ofRows
private theorem box11104_3_gram18_run0_eq : (box11104_3_gram14_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031)) = box11104_3_gram18_run0 := by decide +kernel

private theorem box11104_3_gram18_run : box11104_3_gram14_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031) = box11104_3_gram18_run0 :=
  box11104_3_gram18_run0_eq

def box11104_3_gram18 : Tree 12 := .close 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031
private theorem box11104_3_gram18_checked : box11104_3_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram18_run (by decide +kernel)

def box11104_3_gram14 : Tree 12 := .split 2 0x93647263 3 4 (37664384782054) box11104_3_gram15 box11104_3_gram18
private theorem box11104_3_gram14_checked : box11104_3_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram14_run box11104_3_gram14_left_eq box11104_3_gram14_right_eq box11104_3_gram15_checked box11104_3_gram18_checked

private def box11104_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram13_right.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_3_gram19_run0 : Option (Grid 12) := box11104_3_gram19_run0Rows.map Grid.ofRows
private theorem box11104_3_gram19_run0_eq : (box11104_3_gram13_right.bind (run row11104Orientation.signs 1 0x7263)) = box11104_3_gram19_run0 := by decide +kernel

private theorem box11104_3_gram19_run : box11104_3_gram13_right.bind (run row11104Orientation.signs 1 0x7263) = box11104_3_gram19_run0 :=
  box11104_3_gram19_run0_eq

private def box11104_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram19_run0 0 0 3 4 (37664384782054) false).map Grid.toRows)
private def box11104_3_gram19_left : Option (Grid 12) := box11104_3_gram19_leftRows.map Grid.ofRows
private theorem box11104_3_gram19_left_eq : splitChild? row11104Orientation.signs box11104_3_gram19_run0 0 0 3 4 (37664384782054) false = box11104_3_gram19_left := by decide +kernel

private def box11104_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram19_run0 0 0 3 4 (37664384782054) true).map Grid.toRows)
private def box11104_3_gram19_right : Option (Grid 12) := box11104_3_gram19_rightRows.map Grid.ofRows
private theorem box11104_3_gram19_right_eq : splitChild? row11104Orientation.signs box11104_3_gram19_run0 0 0 3 4 (37664384782054) true = box11104_3_gram19_right := by decide +kernel

private def box11104_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram19_left.bind (run row11104Orientation.signs 29 0xa37675a454a3a643a761b6a9a376a643a376a643b5a8a376a843a643a376a643a376a67474637562653274323240b398936454836543a3414031))).map Grid.toRows)
private def box11104_3_gram20_run0 : Option (Grid 12) := box11104_3_gram20_run0Rows.map Grid.ofRows
private theorem box11104_3_gram20_run0_eq : (box11104_3_gram19_left.bind (run row11104Orientation.signs 29 0xa37675a454a3a643a761b6a9a376a643a376a643b5a8a376a843a643a376a643a376a67474637562653274323240b398936454836543a3414031)) = box11104_3_gram20_run0 := by decide +kernel

private theorem box11104_3_gram20_run : box11104_3_gram19_left.bind (run row11104Orientation.signs 29 0xa37675a454a3a643a761b6a9a376a643a376a643b5a8a376a843a643a376a643a376a67474637562653274323240b398936454836543a3414031) = box11104_3_gram20_run0 :=
  box11104_3_gram20_run0_eq

private def box11104_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram20_run0 0 0 3 6 (99269610860842) false).map Grid.toRows)
private def box11104_3_gram20_left : Option (Grid 12) := box11104_3_gram20_leftRows.map Grid.ofRows
private theorem box11104_3_gram20_left_eq : splitChild? row11104Orientation.signs box11104_3_gram20_run0 0 0 3 6 (99269610860842) false = box11104_3_gram20_left := by decide +kernel

private def box11104_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram20_run0 0 0 3 6 (99269610860842) true).map Grid.toRows)
private def box11104_3_gram20_right : Option (Grid 12) := box11104_3_gram20_rightRows.map Grid.ofRows
private theorem box11104_3_gram20_right_eq : splitChild? row11104Orientation.signs box11104_3_gram20_run0 0 0 3 6 (99269610860842) true = box11104_3_gram20_right := by decide +kernel

private def box11104_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram20_left.bind (run row11104Orientation.signs 9 0x637575a454a3a7637563746354636532a361))).map Grid.toRows)
private def box11104_3_gram21_run0 : Option (Grid 12) := box11104_3_gram21_run0Rows.map Grid.ofRows
private theorem box11104_3_gram21_run0_eq : (box11104_3_gram20_left.bind (run row11104Orientation.signs 9 0x637575a454a3a7637563746354636532a361)) = box11104_3_gram21_run0 := by decide +kernel

private theorem box11104_3_gram21_run : box11104_3_gram20_left.bind (run row11104Orientation.signs 9 0x637575a454a3a7637563746354636532a361) = box11104_3_gram21_run0 :=
  box11104_3_gram21_run0_eq

def box11104_3_gram21 : Tree 12 := .close 9 0x637575a454a3a7637563746354636532a361
private theorem box11104_3_gram21_checked : box11104_3_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_3_gram21_run (by decide +kernel)

private def box11104_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram20_right.bind (run row11104Orientation.signs 22 0x70525042703272613261213054bab4763276b6a572a575a4a254b5736573a76375637463a643a24350436532))).map Grid.toRows)
private def box11104_3_gram22_run0 : Option (Grid 12) := box11104_3_gram22_run0Rows.map Grid.ofRows
private theorem box11104_3_gram22_run0_eq : (box11104_3_gram20_right.bind (run row11104Orientation.signs 22 0x70525042703272613261213054bab4763276b6a572a575a4a254b5736573a76375637463a643a24350436532)) = box11104_3_gram22_run0 := by decide +kernel

private theorem box11104_3_gram22_run : box11104_3_gram20_right.bind (run row11104Orientation.signs 22 0x70525042703272613261213054bab4763276b6a572a575a4a254b5736573a76375637463a643a24350436532) = box11104_3_gram22_run0 :=
  box11104_3_gram22_run0_eq

def box11104_3_gram22 : Tree 12 := .close 22 0x70525042703272613261213054bab4763276b6a572a575a4a254b5736573a76375637463a643a24350436532
private theorem box11104_3_gram22_checked : box11104_3_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram22_run (by decide +kernel)

def box11104_3_gram20 : Tree 12 := .split 29 0xa37675a454a3a643a761b6a9a376a643a376a643b5a8a376a843a643a376a643a376a67474637562653274323240b398936454836543a3414031 3 6 (99269610860842) box11104_3_gram21 box11104_3_gram22
private theorem box11104_3_gram20_checked : box11104_3_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram20_run box11104_3_gram20_left_eq box11104_3_gram20_right_eq box11104_3_gram21_checked box11104_3_gram22_checked

private def box11104_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a253a24365327432a3403240a09770639043a341a04190414031))).map Grid.toRows)
private def box11104_3_gram23_run0 : Option (Grid 12) := box11104_3_gram23_run0Rows.map Grid.ofRows
private theorem box11104_3_gram23_run0_eq : (box11104_3_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a253a24365327432a3403240a09770639043a341a04190414031)) = box11104_3_gram23_run0 := by decide +kernel

private theorem box11104_3_gram23_run : box11104_3_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a253a24365327432a3403240a09770639043a341a04190414031) = box11104_3_gram23_run0 :=
  box11104_3_gram23_run0_eq

def box11104_3_gram23 : Tree 12 := .close 18 0x72a4a76474637263a653a253a24365327432a3403240a09770639043a341a04190414031
private theorem box11104_3_gram23_checked : box11104_3_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram23_run (by decide +kernel)

def box11104_3_gram19 : Tree 12 := .split 1 0x7263 3 4 (37664384782054) box11104_3_gram20 box11104_3_gram23
private theorem box11104_3_gram19_checked : box11104_3_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_3_gram19_run box11104_3_gram19_left_eq box11104_3_gram19_right_eq box11104_3_gram20_checked box11104_3_gram23_checked

def box11104_3_gram13 : Tree 12 := .split 2 0x32404031 3 6 (87492275760242) box11104_3_gram14 box11104_3_gram19
private theorem box11104_3_gram13_checked : box11104_3_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram13_run box11104_3_gram13_left_eq box11104_3_gram13_right_eq box11104_3_gram14_checked box11104_3_gram19_checked

private def box11104_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram12_right.bind (run row11104Orientation.signs 24 0xa7647463a6534362634265327432a3403240a09742a59062a29792647263426392435432603232409364a341a0414031))).map Grid.toRows)
private def box11104_3_gram24_run0 : Option (Grid 12) := box11104_3_gram24_run0Rows.map Grid.ofRows
private theorem box11104_3_gram24_run0_eq : (box11104_3_gram12_right.bind (run row11104Orientation.signs 24 0xa7647463a6534362634265327432a3403240a09742a59062a29792647263426392435432603232409364a341a0414031)) = box11104_3_gram24_run0 := by decide +kernel

private theorem box11104_3_gram24_run : box11104_3_gram12_right.bind (run row11104Orientation.signs 24 0xa7647463a6534362634265327432a3403240a09742a59062a29792647263426392435432603232409364a341a0414031) = box11104_3_gram24_run0 :=
  box11104_3_gram24_run0_eq

def box11104_3_gram24 : Tree 12 := .close 24 0xa7647463a6534362634265327432a3403240a09742a59062a29792647263426392435432603232409364a341a0414031
private theorem box11104_3_gram24_checked : box11104_3_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram24_run (by decide +kernel)

def box11104_3_gram12 : Tree 12 := .split 0 0x0 3 4 (58500504407466) box11104_3_gram13 box11104_3_gram24
private theorem box11104_3_gram12_checked : box11104_3_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_3_gram12_run box11104_3_gram12_left_eq box11104_3_gram12_right_eq box11104_3_gram13_checked box11104_3_gram24_checked

def box11104_3_gram2 : Tree 12 := .split 0 0x0 3 6 (63937605559042) box11104_3_gram3 box11104_3_gram12
private theorem box11104_3_gram2_checked : box11104_3_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram2_run box11104_3_gram2_left_eq box11104_3_gram2_right_eq box11104_3_gram3_checked box11104_3_gram12_checked

private def box11104_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_3_gram25_run0 : Option (Grid 12) := box11104_3_gram25_run0Rows.map Grid.ofRows
private theorem box11104_3_gram25_run0_eq : (box11104_3_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_3_gram25_run0 := by decide +kernel

private theorem box11104_3_gram25_run : box11104_3_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_3_gram25_run0 :=
  box11104_3_gram25_run0_eq

def box11104_3_gram25 : Tree 12 := .close 1 0x3041
private theorem box11104_3_gram25_checked : box11104_3_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram25_run (by decide +kernel)

def box11104_3_gram1 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11104_3_gram2 box11104_3_gram25
private theorem box11104_3_gram1_checked : box11104_3_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram1_run box11104_3_gram1_left_eq box11104_3_gram1_right_eq box11104_3_gram2_checked box11104_3_gram25_checked

private def box11104_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram0_right.bind (run row11104Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11104_3_gram26_run0 : Option (Grid 12) := box11104_3_gram26_run0Rows.map Grid.ofRows
private theorem box11104_3_gram26_run0_eq : (box11104_3_gram0_right.bind (run row11104Orientation.signs 1 0x4361)) = box11104_3_gram26_run0 := by decide +kernel

private theorem box11104_3_gram26_run : box11104_3_gram0_right.bind (run row11104Orientation.signs 1 0x4361) = box11104_3_gram26_run0 :=
  box11104_3_gram26_run0_eq

private def box11104_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram26_run0 0 0 3 4 (73511987176307) false).map Grid.toRows)
private def box11104_3_gram26_left : Option (Grid 12) := box11104_3_gram26_leftRows.map Grid.ofRows
private theorem box11104_3_gram26_left_eq : splitChild? row11104Orientation.signs box11104_3_gram26_run0 0 0 3 4 (73511987176307) false = box11104_3_gram26_left := by decide +kernel

private def box11104_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram26_run0 0 0 3 4 (73511987176307) true).map Grid.toRows)
private def box11104_3_gram26_right : Option (Grid 12) := box11104_3_gram26_rightRows.map Grid.ofRows
private theorem box11104_3_gram26_right_eq : splitChild? row11104Orientation.signs box11104_3_gram26_run0 0 0 3 4 (73511987176307) true = box11104_3_gram26_right := by decide +kernel

private theorem box11104_3_gram27_run : box11104_3_gram26_left.bind (run row11104Orientation.signs 0 0x0) = box11104_3_gram26_left :=
  run_from_zero row11104Orientation.signs 0 box11104_3_gram26_left

private def box11104_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram26_left 0 0 3 6 (144034099672221) false).map Grid.toRows)
private def box11104_3_gram27_left : Option (Grid 12) := box11104_3_gram27_leftRows.map Grid.ofRows
private theorem box11104_3_gram27_left_eq : splitChild? row11104Orientation.signs box11104_3_gram26_left 0 0 3 6 (144034099672221) false = box11104_3_gram27_left := by decide +kernel

private def box11104_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram26_left 0 0 3 6 (144034099672221) true).map Grid.toRows)
private def box11104_3_gram27_right : Option (Grid 12) := box11104_3_gram27_rightRows.map Grid.ofRows
private theorem box11104_3_gram27_right_eq : splitChild? row11104Orientation.signs box11104_3_gram26_left 0 0 3 6 (144034099672221) true = box11104_3_gram27_right := by decide +kernel

private theorem box11104_3_gram28_run : box11104_3_gram27_left.bind (run row11104Orientation.signs 0 0x0) = box11104_3_gram27_left :=
  run_from_zero row11104Orientation.signs 0 box11104_3_gram27_left

private def box11104_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram27_left 0 0 3 4 (45170126166474) false).map Grid.toRows)
private def box11104_3_gram28_left : Option (Grid 12) := box11104_3_gram28_leftRows.map Grid.ofRows
private theorem box11104_3_gram28_left_eq : splitChild? row11104Orientation.signs box11104_3_gram27_left 0 0 3 4 (45170126166474) false = box11104_3_gram28_left := by decide +kernel

private def box11104_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram27_left 0 0 3 4 (45170126166474) true).map Grid.toRows)
private def box11104_3_gram28_right : Option (Grid 12) := box11104_3_gram28_rightRows.map Grid.ofRows
private theorem box11104_3_gram28_right_eq : splitChild? row11104Orientation.signs box11104_3_gram27_left 0 0 3 4 (45170126166474) true = box11104_3_gram28_right := by decide +kernel

private def box11104_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram28_left.bind (run row11104Orientation.signs 11 0x74329083726392433240b398936432646543a3414031))).map Grid.toRows)
private def box11104_3_gram29_run0 : Option (Grid 12) := box11104_3_gram29_run0Rows.map Grid.ofRows
private theorem box11104_3_gram29_run0_eq : (box11104_3_gram28_left.bind (run row11104Orientation.signs 11 0x74329083726392433240b398936432646543a3414031)) = box11104_3_gram29_run0 := by decide +kernel

private theorem box11104_3_gram29_run : box11104_3_gram28_left.bind (run row11104Orientation.signs 11 0x74329083726392433240b398936432646543a3414031) = box11104_3_gram29_run0 :=
  box11104_3_gram29_run0_eq

private def box11104_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram29_run0 0 0 3 6 (127540522816832) false).map Grid.toRows)
private def box11104_3_gram29_left : Option (Grid 12) := box11104_3_gram29_leftRows.map Grid.ofRows
private theorem box11104_3_gram29_left_eq : splitChild? row11104Orientation.signs box11104_3_gram29_run0 0 0 3 6 (127540522816832) false = box11104_3_gram29_left := by decide +kernel

private def box11104_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_3_gram29_run0 0 0 3 6 (127540522816832) true).map Grid.toRows)
private def box11104_3_gram29_right : Option (Grid 12) := box11104_3_gram29_rightRows.map Grid.ofRows
private theorem box11104_3_gram29_right_eq : splitChild? row11104Orientation.signs box11104_3_gram29_run0 0 0 3 6 (127540522816832) true = box11104_3_gram29_right := by decide +kernel

private def box11104_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram29_left.bind (run row11104Orientation.signs 32 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54bab4a7a097a79070639062506260526573504354ba75b8b57375a454a3b5638753a243a0439043b4a7a397a376a6749364b6738763756374635463756265326031))).map Grid.toRows)
private def box11104_3_gram30_run0 : Option (Grid 12) := box11104_3_gram30_run0Rows.map Grid.ofRows
private theorem box11104_3_gram30_run0_eq : (box11104_3_gram29_left.bind (run row11104Orientation.signs 32 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54bab4a7a097a79070639062506260526573504354ba75b8b57375a454a3b5638753a243a0439043b4a7a397a376a6749364b6738763756374635463756265326031)) = box11104_3_gram30_run0 := by decide +kernel

private def box11104_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram30_run0.bind (run row11104Orientation.signs 27 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54ba))).map Grid.toRows)
private def box11104_3_gram30_run32 : Option (Grid 12) := box11104_3_gram30_run32Rows.map Grid.ofRows
private theorem box11104_3_gram30_run32_eq : (box11104_3_gram30_run0.bind (run row11104Orientation.signs 27 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54ba)) = box11104_3_gram30_run32 := by decide +kernel

private theorem box11104_3_gram30_run : box11104_3_gram29_left.bind (run row11104Orientation.signs 59 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54bab4a7a097a79070639062506260526573504354ba75b8b57375a454a3b5638753a243a0439043b4a7a397a376a6749364b6738763756374635463756265326031) = box11104_3_gram30_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54bab4a7a097a79070639062506260526573504354ba75b8b57375a454a3b5638753a243a0439043b4a7a397a376a6749364b6738763756374635463756265326031 box11104_3_gram30_run0_eq (box11104_3_gram30_run32_eq)

def box11104_3_gram30 : Tree 12 := .close 59 0x21757265716551836573756372638163516361532153517253625162635251426532726132402130327672a540a5a254657375ba54bab4a7a097a79070639062506260526573504354ba75b8b57375a454a3b5638753a243a0439043b4a7a397a376a6749364b6738763756374635463756265326031
private theorem box11104_3_gram30_checked : box11104_3_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box11104_3_gram30_run (by decide +kernel)

private def box11104_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram29_right.bind (run row11104Orientation.signs 12 0xb376b36565b3b673b563b6536532b398b39793643264b673))).map Grid.toRows)
private def box11104_3_gram31_run0 : Option (Grid 12) := box11104_3_gram31_run0Rows.map Grid.ofRows
private theorem box11104_3_gram31_run0_eq : (box11104_3_gram29_right.bind (run row11104Orientation.signs 12 0xb376b36565b3b673b563b6536532b398b39793643264b673)) = box11104_3_gram31_run0 := by decide +kernel

private theorem box11104_3_gram31_run : box11104_3_gram29_right.bind (run row11104Orientation.signs 12 0xb376b36565b3b673b563b6536532b398b39793643264b673) = box11104_3_gram31_run0 :=
  box11104_3_gram31_run0_eq

def box11104_3_gram31 : Tree 12 := .close 12 0xb376b36565b3b673b563b6536532b398b39793643264b673
private theorem box11104_3_gram31_checked : box11104_3_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram31_run (by decide +kernel)

def box11104_3_gram29 : Tree 12 := .split 11 0x74329083726392433240b398936432646543a3414031 3 6 (127540522816832) box11104_3_gram30 box11104_3_gram31
private theorem box11104_3_gram29_checked : box11104_3_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram29_run box11104_3_gram29_left_eq box11104_3_gram29_right_eq box11104_3_gram30_checked box11104_3_gram31_checked

private def box11104_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_3_gram32_run0 : Option (Grid 12) := box11104_3_gram32_run0Rows.map Grid.ofRows
private theorem box11104_3_gram32_run0_eq : (box11104_3_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_3_gram32_run0 := by decide +kernel

private theorem box11104_3_gram32_run : box11104_3_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_3_gram32_run0 :=
  box11104_3_gram32_run0_eq

def box11104_3_gram32 : Tree 12 := .close 3 0x432032644031
private theorem box11104_3_gram32_checked : box11104_3_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram32_run (by decide +kernel)

def box11104_3_gram28 : Tree 12 := .split 0 0x0 3 4 (45170126166474) box11104_3_gram29 box11104_3_gram32
private theorem box11104_3_gram28_checked : box11104_3_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram28_run box11104_3_gram28_left_eq box11104_3_gram28_right_eq box11104_3_gram29_checked box11104_3_gram32_checked

private def box11104_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_3_gram33_run0 : Option (Grid 12) := box11104_3_gram33_run0Rows.map Grid.ofRows
private theorem box11104_3_gram33_run0_eq : (box11104_3_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_3_gram33_run0 := by decide +kernel

private theorem box11104_3_gram33_run : box11104_3_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_3_gram33_run0 :=
  box11104_3_gram33_run0_eq

def box11104_3_gram33 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_3_gram33_checked : box11104_3_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram33_run (by decide +kernel)

def box11104_3_gram27 : Tree 12 := .split 0 0x0 3 6 (144034099672221) box11104_3_gram28 box11104_3_gram33
private theorem box11104_3_gram27_checked : box11104_3_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box11104_3_gram27_run box11104_3_gram27_left_eq box11104_3_gram27_right_eq box11104_3_gram28_checked box11104_3_gram33_checked

private def box11104_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_3_gram26_right.bind (run row11104Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11104_3_gram34_run0 : Option (Grid 12) := box11104_3_gram34_run0Rows.map Grid.ofRows
private theorem box11104_3_gram34_run0_eq : (box11104_3_gram26_right.bind (run row11104Orientation.signs 2 0x31203264)) = box11104_3_gram34_run0 := by decide +kernel

private theorem box11104_3_gram34_run : box11104_3_gram26_right.bind (run row11104Orientation.signs 2 0x31203264) = box11104_3_gram34_run0 :=
  box11104_3_gram34_run0_eq

def box11104_3_gram34 : Tree 12 := .close 2 0x31203264
private theorem box11104_3_gram34_checked : box11104_3_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box11104_3_gram34_run (by decide +kernel)

def box11104_3_gram26 : Tree 12 := .split 1 0x4361 3 4 (73511987176307) box11104_3_gram27 box11104_3_gram34
private theorem box11104_3_gram26_checked : box11104_3_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_3_gram26_run box11104_3_gram26_left_eq box11104_3_gram26_right_eq box11104_3_gram27_checked box11104_3_gram34_checked

def box11104_3_gram0 : Tree 12 := .split 4 0x321051a4a197a7b9 3 6 (111046945961443) box11104_3_gram1 box11104_3_gram26
private theorem box11104_3_gram0_checked : box11104_3_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_3_start = true :=
  Tree.checkToFrom_split_eq box11104_3_gram0_run box11104_3_gram0_left_eq box11104_3_gram0_right_eq box11104_3_gram1_checked box11104_3_gram26_checked

def box11104_3 : CoherenceTree 12 := .box box11104_3_gram0

theorem box11104_3_checked : box11104_3.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11104_3_gram0)
    box11104_3_start_eq box11104_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
