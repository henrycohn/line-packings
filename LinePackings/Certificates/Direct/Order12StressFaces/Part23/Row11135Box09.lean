module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11135_9_start : Option (Grid 12) := box11135_9_startRows.map Grid.ofRows
private theorem box11135_9_start_eq : (some (angleStart row11135Pattern row11135Cuts (207112806300908, 207482242207841))) = box11135_9_start := by decide +kernel

private def box11135_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_start.bind (run row11135Orientation.signs 5 0x65b2b26565b2b26585b6))).map Grid.toRows)
private def box11135_9_gram0_run0 : Option (Grid 12) := box11135_9_gram0_run0Rows.map Grid.ofRows
private theorem box11135_9_gram0_run0_eq : (box11135_9_start.bind (run row11135Orientation.signs 5 0x65b2b26565b2b26585b6)) = box11135_9_gram0_run0 := by decide +kernel

private theorem box11135_9_gram0_run : box11135_9_start.bind (run row11135Orientation.signs 5 0x65b2b26565b2b26585b6) = box11135_9_gram0_run0 :=
  box11135_9_gram0_run0_eq

private def box11135_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram0_run0 0 0 3 6 (115695772623362) false).map Grid.toRows)
private def box11135_9_gram0_left : Option (Grid 12) := box11135_9_gram0_leftRows.map Grid.ofRows
private theorem box11135_9_gram0_left_eq : splitChild? row11135Orientation.signs box11135_9_gram0_run0 0 0 3 6 (115695772623362) false = box11135_9_gram0_left := by decide +kernel

private def box11135_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram0_run0 0 0 3 6 (115695772623362) true).map Grid.toRows)
private def box11135_9_gram0_right : Option (Grid 12) := box11135_9_gram0_rightRows.map Grid.ofRows
private theorem box11135_9_gram0_right_eq : splitChild? row11135Orientation.signs box11135_9_gram0_run0 0 0 3 6 (115695772623362) true = box11135_9_gram0_right := by decide +kernel

private def box11135_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram0_left.bind (run row11135Orientation.signs 1 0xb376))).map Grid.toRows)
private def box11135_9_gram1_run0 : Option (Grid 12) := box11135_9_gram1_run0Rows.map Grid.ofRows
private theorem box11135_9_gram1_run0_eq : (box11135_9_gram0_left.bind (run row11135Orientation.signs 1 0xb376)) = box11135_9_gram1_run0 := by decide +kernel

private theorem box11135_9_gram1_run : box11135_9_gram0_left.bind (run row11135Orientation.signs 1 0xb376) = box11135_9_gram1_run0 :=
  box11135_9_gram1_run0_eq

private def box11135_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram1_run0 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11135_9_gram1_left : Option (Grid 12) := box11135_9_gram1_leftRows.map Grid.ofRows
private theorem box11135_9_gram1_left_eq : splitChild? row11135Orientation.signs box11135_9_gram1_run0 0 0 3 4 (103172542534525) false = box11135_9_gram1_left := by decide +kernel

private def box11135_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram1_run0 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11135_9_gram1_right : Option (Grid 12) := box11135_9_gram1_rightRows.map Grid.ofRows
private theorem box11135_9_gram1_right_eq : splitChild? row11135Orientation.signs box11135_9_gram1_run0 0 0 3 4 (103172542534525) true = box11135_9_gram1_right := by decide +kernel

private def box11135_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram1_left.bind (run row11135Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11135_9_gram2_run0 : Option (Grid 12) := box11135_9_gram2_run0Rows.map Grid.ofRows
private theorem box11135_9_gram2_run0_eq : (box11135_9_gram1_left.bind (run row11135Orientation.signs 3 0x321021404031)) = box11135_9_gram2_run0 := by decide +kernel

private theorem box11135_9_gram2_run : box11135_9_gram1_left.bind (run row11135Orientation.signs 3 0x321021404031) = box11135_9_gram2_run0 :=
  box11135_9_gram2_run0_eq

private def box11135_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram2_run0 0 0 3 6 (71635334287729) false).map Grid.toRows)
private def box11135_9_gram2_left : Option (Grid 12) := box11135_9_gram2_leftRows.map Grid.ofRows
private theorem box11135_9_gram2_left_eq : splitChild? row11135Orientation.signs box11135_9_gram2_run0 0 0 3 6 (71635334287729) false = box11135_9_gram2_left := by decide +kernel

private def box11135_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram2_run0 0 0 3 6 (71635334287729) true).map Grid.toRows)
private def box11135_9_gram2_right : Option (Grid 12) := box11135_9_gram2_rightRows.map Grid.ofRows
private theorem box11135_9_gram2_right_eq : splitChild? row11135Orientation.signs box11135_9_gram2_run0 0 0 3 6 (71635334287729) true = box11135_9_gram2_right := by decide +kernel

private def box11135_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram2_left.bind (run row11135Orientation.signs 11 0x632032966394924393b8b398b9a7b3769364ba636031))).map Grid.toRows)
private def box11135_9_gram3_run0 : Option (Grid 12) := box11135_9_gram3_run0Rows.map Grid.ofRows
private theorem box11135_9_gram3_run0_eq : (box11135_9_gram2_left.bind (run row11135Orientation.signs 11 0x632032966394924393b8b398b9a7b3769364ba636031)) = box11135_9_gram3_run0 := by decide +kernel

private theorem box11135_9_gram3_run : box11135_9_gram2_left.bind (run row11135Orientation.signs 11 0x632032966394924393b8b398b9a7b3769364ba636031) = box11135_9_gram3_run0 :=
  box11135_9_gram3_run0_eq

def box11135_9_gram3 : Tree 12 := .close 11 0x632032966394924393b8b398b9a7b3769364ba636031
private theorem box11135_9_gram3_checked : box11135_9_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_9_gram3_run (by decide +kernel)

private theorem box11135_9_gram4_run : box11135_9_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_9_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_9_gram2_right

private def box11135_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11135_9_gram4_left : Option (Grid 12) := box11135_9_gram4_leftRows.map Grid.ofRows
private theorem box11135_9_gram4_left_eq : splitChild? row11135Orientation.signs box11135_9_gram2_right 0 0 3 4 (63244974698219) false = box11135_9_gram4_left := by decide +kernel

private def box11135_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11135_9_gram4_right : Option (Grid 12) := box11135_9_gram4_rightRows.map Grid.ofRows
private theorem box11135_9_gram4_right_eq : splitChild? row11135Orientation.signs box11135_9_gram2_right 0 0 3 4 (63244974698219) true = box11135_9_gram4_right := by decide +kernel

private def box11135_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram4_left.bind (run row11135Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11135_9_gram5_run0 : Option (Grid 12) := box11135_9_gram5_run0Rows.map Grid.ofRows
private theorem box11135_9_gram5_run0_eq : (box11135_9_gram4_left.bind (run row11135Orientation.signs 1 0x9364)) = box11135_9_gram5_run0 := by decide +kernel

private theorem box11135_9_gram5_run : box11135_9_gram4_left.bind (run row11135Orientation.signs 1 0x9364) = box11135_9_gram5_run0 :=
  box11135_9_gram5_run0_eq

private def box11135_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram5_run0 0 0 3 6 (93665553455545) false).map Grid.toRows)
private def box11135_9_gram5_left : Option (Grid 12) := box11135_9_gram5_leftRows.map Grid.ofRows
private theorem box11135_9_gram5_left_eq : splitChild? row11135Orientation.signs box11135_9_gram5_run0 0 0 3 6 (93665553455545) false = box11135_9_gram5_left := by decide +kernel

private def box11135_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram5_run0 0 0 3 6 (93665553455545) true).map Grid.toRows)
private def box11135_9_gram5_right : Option (Grid 12) := box11135_9_gram5_rightRows.map Grid.ofRows
private theorem box11135_9_gram5_right_eq : splitChild? row11135Orientation.signs box11135_9_gram5_run0 0 0 3 6 (93665553455545) true = box11135_9_gram5_right := by decide +kernel

private def box11135_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643))).map Grid.toRows)
private def box11135_9_gram6_run0 : Option (Grid 12) := box11135_9_gram6_run0Rows.map Grid.ofRows
private theorem box11135_9_gram6_run0_eq : (box11135_9_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643)) = box11135_9_gram6_run0 := by decide +kernel

private theorem box11135_9_gram6_run : box11135_9_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643) = box11135_9_gram6_run0 :=
  box11135_9_gram6_run0_eq

def box11135_9_gram6 : Tree 12 := .close 6 0x946393b8b9a7b3a6ba63a643
private theorem box11135_9_gram6_checked : box11135_9_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_9_gram6_run (by decide +kernel)

private def box11135_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram5_right.bind (run row11135Orientation.signs 4 0xb398b9a7ba63a643))).map Grid.toRows)
private def box11135_9_gram7_run0 : Option (Grid 12) := box11135_9_gram7_run0Rows.map Grid.ofRows
private theorem box11135_9_gram7_run0_eq : (box11135_9_gram5_right.bind (run row11135Orientation.signs 4 0xb398b9a7ba63a643)) = box11135_9_gram7_run0 := by decide +kernel

private theorem box11135_9_gram7_run : box11135_9_gram5_right.bind (run row11135Orientation.signs 4 0xb398b9a7ba63a643) = box11135_9_gram7_run0 :=
  box11135_9_gram7_run0_eq

private def box11135_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram7_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11135_9_gram7_left : Option (Grid 12) := box11135_9_gram7_leftRows.map Grid.ofRows
private theorem box11135_9_gram7_left_eq : splitChild? row11135Orientation.signs box11135_9_gram7_run0 0 0 3 4 (43281190780066) false = box11135_9_gram7_left := by decide +kernel

private def box11135_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram7_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11135_9_gram7_right : Option (Grid 12) := box11135_9_gram7_rightRows.map Grid.ofRows
private theorem box11135_9_gram7_right_eq : splitChild? row11135Orientation.signs box11135_9_gram7_run0 0 0 3 4 (43281190780066) true = box11135_9_gram7_right := by decide +kernel

private def box11135_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram7_left.bind (run row11135Orientation.signs 17 0xb364b6a3b4a3ba63b4323240b398a3b7b9a7b4a774a6b3a6a9649364ba63a6434031))).map Grid.toRows)
private def box11135_9_gram8_run0 : Option (Grid 12) := box11135_9_gram8_run0Rows.map Grid.ofRows
private theorem box11135_9_gram8_run0_eq : (box11135_9_gram7_left.bind (run row11135Orientation.signs 17 0xb364b6a3b4a3ba63b4323240b398a3b7b9a7b4a774a6b3a6a9649364ba63a6434031)) = box11135_9_gram8_run0 := by decide +kernel

private theorem box11135_9_gram8_run : box11135_9_gram7_left.bind (run row11135Orientation.signs 17 0xb364b6a3b4a3ba63b4323240b398a3b7b9a7b4a774a6b3a6a9649364ba63a6434031) = box11135_9_gram8_run0 :=
  box11135_9_gram8_run0_eq

def box11135_9_gram8 : Tree 12 := .close 17 0xb364b6a3b4a3ba63b4323240b398a3b7b9a7b4a774a6b3a6a9649364ba63a6434031
private theorem box11135_9_gram8_checked : box11135_9_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_9_gram8_run (by decide +kernel)

private def box11135_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram7_right.bind (run row11135Orientation.signs 11 0x32b6b2a5ba63a2433240b398b9a7a9649364a6434031))).map Grid.toRows)
private def box11135_9_gram9_run0 : Option (Grid 12) := box11135_9_gram9_run0Rows.map Grid.ofRows
private theorem box11135_9_gram9_run0_eq : (box11135_9_gram7_right.bind (run row11135Orientation.signs 11 0x32b6b2a5ba63a2433240b398b9a7a9649364a6434031)) = box11135_9_gram9_run0 := by decide +kernel

private theorem box11135_9_gram9_run : box11135_9_gram7_right.bind (run row11135Orientation.signs 11 0x32b6b2a5ba63a2433240b398b9a7a9649364a6434031) = box11135_9_gram9_run0 :=
  box11135_9_gram9_run0_eq

def box11135_9_gram9 : Tree 12 := .close 11 0x32b6b2a5ba63a2433240b398b9a7a9649364a6434031
private theorem box11135_9_gram9_checked : box11135_9_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram9_run (by decide +kernel)

def box11135_9_gram7 : Tree 12 := .split 4 0xb398b9a7ba63a643 3 4 (43281190780066) box11135_9_gram8 box11135_9_gram9
private theorem box11135_9_gram7_checked : box11135_9_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_9_gram7_run box11135_9_gram7_left_eq box11135_9_gram7_right_eq box11135_9_gram8_checked box11135_9_gram9_checked

def box11135_9_gram5 : Tree 12 := .split 1 0x9364 3 6 (93665553455545) box11135_9_gram6 box11135_9_gram7
private theorem box11135_9_gram5_checked : box11135_9_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram5_run box11135_9_gram5_left_eq box11135_9_gram5_right_eq box11135_9_gram6_checked box11135_9_gram7_checked

private def box11135_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram4_right.bind (run row11135Orientation.signs 8 0x926442639243536232409364a6434031))).map Grid.toRows)
private def box11135_9_gram10_run0 : Option (Grid 12) := box11135_9_gram10_run0Rows.map Grid.ofRows
private theorem box11135_9_gram10_run0_eq : (box11135_9_gram4_right.bind (run row11135Orientation.signs 8 0x926442639243536232409364a6434031)) = box11135_9_gram10_run0 := by decide +kernel

private theorem box11135_9_gram10_run : box11135_9_gram4_right.bind (run row11135Orientation.signs 8 0x926442639243536232409364a6434031) = box11135_9_gram10_run0 :=
  box11135_9_gram10_run0_eq

private def box11135_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram10_run0 0 0 3 6 (92757001739448) false).map Grid.toRows)
private def box11135_9_gram10_left : Option (Grid 12) := box11135_9_gram10_leftRows.map Grid.ofRows
private theorem box11135_9_gram10_left_eq : splitChild? row11135Orientation.signs box11135_9_gram10_run0 0 0 3 6 (92757001739448) false = box11135_9_gram10_left := by decide +kernel

private def box11135_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram10_run0 0 0 3 6 (92757001739448) true).map Grid.toRows)
private def box11135_9_gram10_right : Option (Grid 12) := box11135_9_gram10_rightRows.map Grid.ofRows
private theorem box11135_9_gram10_right_eq : splitChild? row11135Orientation.signs box11135_9_gram10_run0 0 0 3 6 (92757001739448) true = box11135_9_gram10_right := by decide +kernel

private def box11135_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram10_left.bind (run row11135Orientation.signs 19 0xa3b2b398b9a7a2b5b265b2639362ba326532324053b8b398b9a7b3769264ba63a26342639362))).map Grid.toRows)
private def box11135_9_gram11_run0 : Option (Grid 12) := box11135_9_gram11_run0Rows.map Grid.ofRows
private theorem box11135_9_gram11_run0_eq : (box11135_9_gram10_left.bind (run row11135Orientation.signs 19 0xa3b2b398b9a7a2b5b265b2639362ba326532324053b8b398b9a7b3769264ba63a26342639362)) = box11135_9_gram11_run0 := by decide +kernel

private theorem box11135_9_gram11_run : box11135_9_gram10_left.bind (run row11135Orientation.signs 19 0xa3b2b398b9a7a2b5b265b2639362ba326532324053b8b398b9a7b3769264ba63a26342639362) = box11135_9_gram11_run0 :=
  box11135_9_gram11_run0_eq

def box11135_9_gram11 : Tree 12 := .close 19 0xa3b2b398b9a7a2b5b265b2639362ba326532324053b8b398b9a7b3769264ba63a26342639362
private theorem box11135_9_gram11_checked : box11135_9_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_9_gram11_run (by decide +kernel)

private def box11135_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_9_gram12_run0 : Option (Grid 12) := box11135_9_gram12_run0Rows.map Grid.ofRows
private theorem box11135_9_gram12_run0_eq : (box11135_9_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_9_gram12_run0 := by decide +kernel

private theorem box11135_9_gram12_run : box11135_9_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_9_gram12_run0 :=
  box11135_9_gram12_run0_eq

def box11135_9_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_9_gram12_checked : box11135_9_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram12_run (by decide +kernel)

def box11135_9_gram10 : Tree 12 := .split 8 0x926442639243536232409364a6434031 3 6 (92757001739448) box11135_9_gram11 box11135_9_gram12
private theorem box11135_9_gram10_checked : box11135_9_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_9_gram10_run box11135_9_gram10_left_eq box11135_9_gram10_right_eq box11135_9_gram11_checked box11135_9_gram12_checked

def box11135_9_gram4 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11135_9_gram5 box11135_9_gram10
private theorem box11135_9_gram4_checked : box11135_9_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_9_gram4_run box11135_9_gram4_left_eq box11135_9_gram4_right_eq box11135_9_gram5_checked box11135_9_gram10_checked

def box11135_9_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (71635334287729) box11135_9_gram3 box11135_9_gram4
private theorem box11135_9_gram2_checked : box11135_9_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram2_run box11135_9_gram2_left_eq box11135_9_gram2_right_eq box11135_9_gram3_checked box11135_9_gram4_checked

private def box11135_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_9_gram13_run0 : Option (Grid 12) := box11135_9_gram13_run0Rows.map Grid.ofRows
private theorem box11135_9_gram13_run0_eq : (box11135_9_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_9_gram13_run0 := by decide +kernel

private theorem box11135_9_gram13_run : box11135_9_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_9_gram13_run0 :=
  box11135_9_gram13_run0_eq

def box11135_9_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_9_gram13_checked : box11135_9_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram13_run (by decide +kernel)

def box11135_9_gram1 : Tree 12 := .split 1 0xb376 3 4 (103172542534525) box11135_9_gram2 box11135_9_gram13
private theorem box11135_9_gram1_checked : box11135_9_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram1_run box11135_9_gram1_left_eq box11135_9_gram1_right_eq box11135_9_gram2_checked box11135_9_gram13_checked

private def box11135_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram0_right.bind (run row11135Orientation.signs 3 0x849643618631))).map Grid.toRows)
private def box11135_9_gram14_run0 : Option (Grid 12) := box11135_9_gram14_run0Rows.map Grid.ofRows
private theorem box11135_9_gram14_run0_eq : (box11135_9_gram0_right.bind (run row11135Orientation.signs 3 0x849643618631)) = box11135_9_gram14_run0 := by decide +kernel

private theorem box11135_9_gram14_run : box11135_9_gram0_right.bind (run row11135Orientation.signs 3 0x849643618631) = box11135_9_gram14_run0 :=
  box11135_9_gram14_run0_eq

private def box11135_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram14_run0 0 0 3 4 (71948552085105) false).map Grid.toRows)
private def box11135_9_gram14_left : Option (Grid 12) := box11135_9_gram14_leftRows.map Grid.ofRows
private theorem box11135_9_gram14_left_eq : splitChild? row11135Orientation.signs box11135_9_gram14_run0 0 0 3 4 (71948552085105) false = box11135_9_gram14_left := by decide +kernel

private def box11135_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram14_run0 0 0 3 4 (71948552085105) true).map Grid.toRows)
private def box11135_9_gram14_right : Option (Grid 12) := box11135_9_gram14_rightRows.map Grid.ofRows
private theorem box11135_9_gram14_right_eq : splitChild? row11135Orientation.signs box11135_9_gram14_run0 0 0 3 4 (71948552085105) true = box11135_9_gram14_right := by decide +kernel

private def box11135_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram14_left.bind (run row11135Orientation.signs 9 0x726132102130321021303210213063943264))).map Grid.toRows)
private def box11135_9_gram15_run0 : Option (Grid 12) := box11135_9_gram15_run0Rows.map Grid.ofRows
private theorem box11135_9_gram15_run0_eq : (box11135_9_gram14_left.bind (run row11135Orientation.signs 9 0x726132102130321021303210213063943264)) = box11135_9_gram15_run0 := by decide +kernel

private theorem box11135_9_gram15_run : box11135_9_gram14_left.bind (run row11135Orientation.signs 9 0x726132102130321021303210213063943264) = box11135_9_gram15_run0 :=
  box11135_9_gram15_run0_eq

private def box11135_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram15_run0 0 0 3 6 (142210737712276) false).map Grid.toRows)
private def box11135_9_gram15_left : Option (Grid 12) := box11135_9_gram15_leftRows.map Grid.ofRows
private theorem box11135_9_gram15_left_eq : splitChild? row11135Orientation.signs box11135_9_gram15_run0 0 0 3 6 (142210737712276) false = box11135_9_gram15_left := by decide +kernel

private def box11135_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram15_run0 0 0 3 6 (142210737712276) true).map Grid.toRows)
private def box11135_9_gram15_right : Option (Grid 12) := box11135_9_gram15_rightRows.map Grid.ofRows
private theorem box11135_9_gram15_right_eq : splitChild? row11135Orientation.signs box11135_9_gram15_run0 0 0 3 6 (142210737712276) true = box11135_9_gram15_right := by decide +kernel

private theorem box11135_9_gram16_run : box11135_9_gram15_left.bind (run row11135Orientation.signs 0 0x0) = box11135_9_gram15_left :=
  run_from_zero row11135Orientation.signs 0 box11135_9_gram15_left

private def box11135_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram15_left 0 0 3 4 (47632979473509) false).map Grid.toRows)
private def box11135_9_gram16_left : Option (Grid 12) := box11135_9_gram16_leftRows.map Grid.ofRows
private theorem box11135_9_gram16_left_eq : splitChild? row11135Orientation.signs box11135_9_gram15_left 0 0 3 4 (47632979473509) false = box11135_9_gram16_left := by decide +kernel

private def box11135_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram15_left 0 0 3 4 (47632979473509) true).map Grid.toRows)
private def box11135_9_gram16_right : Option (Grid 12) := box11135_9_gram16_rightRows.map Grid.ofRows
private theorem box11135_9_gram16_right_eq : splitChild? row11135Orientation.signs box11135_9_gram15_left 0 0 3 4 (47632979473509) true = box11135_9_gram16_right := by decide +kernel

private def box11135_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram16_left.bind (run row11135Orientation.signs 13 0x321074322130321021303210a6947263a9432130936432644031))).map Grid.toRows)
private def box11135_9_gram17_run0 : Option (Grid 12) := box11135_9_gram17_run0Rows.map Grid.ofRows
private theorem box11135_9_gram17_run0_eq : (box11135_9_gram16_left.bind (run row11135Orientation.signs 13 0x321074322130321021303210a6947263a9432130936432644031)) = box11135_9_gram17_run0 := by decide +kernel

private theorem box11135_9_gram17_run : box11135_9_gram16_left.bind (run row11135Orientation.signs 13 0x321074322130321021303210a6947263a9432130936432644031) = box11135_9_gram17_run0 :=
  box11135_9_gram17_run0_eq

private def box11135_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram17_run0 0 0 3 6 (128953255167819) false).map Grid.toRows)
private def box11135_9_gram17_left : Option (Grid 12) := box11135_9_gram17_leftRows.map Grid.ofRows
private theorem box11135_9_gram17_left_eq : splitChild? row11135Orientation.signs box11135_9_gram17_run0 0 0 3 6 (128953255167819) false = box11135_9_gram17_left := by decide +kernel

private def box11135_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram17_run0 0 0 3 6 (128953255167819) true).map Grid.toRows)
private def box11135_9_gram17_right : Option (Grid 12) := box11135_9_gram17_rightRows.map Grid.ofRows
private theorem box11135_9_gram17_right_eq : splitChild? row11135Orientation.signs box11135_9_gram17_run0 0 0 3 6 (128953255167819) true = box11135_9_gram17_right := by decide +kernel

private def box11135_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram17_left.bind (run row11135Orientation.signs 12 0xb4a7ba63b398b9a7ba63b398b9a7a9649364ba637463a643))).map Grid.toRows)
private def box11135_9_gram18_run0 : Option (Grid 12) := box11135_9_gram18_run0Rows.map Grid.ofRows
private theorem box11135_9_gram18_run0_eq : (box11135_9_gram17_left.bind (run row11135Orientation.signs 12 0xb4a7ba63b398b9a7ba63b398b9a7a9649364ba637463a643)) = box11135_9_gram18_run0 := by decide +kernel

private theorem box11135_9_gram18_run : box11135_9_gram17_left.bind (run row11135Orientation.signs 12 0xb4a7ba63b398b9a7ba63b398b9a7a9649364ba637463a643) = box11135_9_gram18_run0 :=
  box11135_9_gram18_run0_eq

private def box11135_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram18_run0 0 0 3 4 (35475193167711) false).map Grid.toRows)
private def box11135_9_gram18_left : Option (Grid 12) := box11135_9_gram18_leftRows.map Grid.ofRows
private theorem box11135_9_gram18_left_eq : splitChild? row11135Orientation.signs box11135_9_gram18_run0 0 0 3 4 (35475193167711) false = box11135_9_gram18_left := by decide +kernel

private def box11135_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_9_gram18_run0 0 0 3 4 (35475193167711) true).map Grid.toRows)
private def box11135_9_gram18_right : Option (Grid 12) := box11135_9_gram18_rightRows.map Grid.ofRows
private theorem box11135_9_gram18_right_eq : splitChild? row11135Orientation.signs box11135_9_gram18_run0 0 0 3 4 (35475193167711) true = box11135_9_gram18_right := by decide +kernel

private def box11135_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram18_left.bind (run row11135Orientation.signs 26 0xb2a4a2b342b3b4a3ba63b243b342b4323240b398a3b7b9a7b4a7b3a6a2b5b2a5a96493643264ba637463a643b243a243b3424031))).map Grid.toRows)
private def box11135_9_gram19_run0 : Option (Grid 12) := box11135_9_gram19_run0Rows.map Grid.ofRows
private theorem box11135_9_gram19_run0_eq : (box11135_9_gram18_left.bind (run row11135Orientation.signs 26 0xb2a4a2b342b3b4a3ba63b243b342b4323240b398a3b7b9a7b4a7b3a6a2b5b2a5a96493643264ba637463a643b243a243b3424031)) = box11135_9_gram19_run0 := by decide +kernel

private theorem box11135_9_gram19_run : box11135_9_gram18_left.bind (run row11135Orientation.signs 26 0xb2a4a2b342b3b4a3ba63b243b342b4323240b398a3b7b9a7b4a7b3a6a2b5b2a5a96493643264ba637463a643b243a243b3424031) = box11135_9_gram19_run0 :=
  box11135_9_gram19_run0_eq

def box11135_9_gram19 : Tree 12 := .close 26 0xb2a4a2b342b3b4a3ba63b243b342b4323240b398a3b7b9a7b4a7b3a6a2b5b2a5a96493643264ba637463a643b243a243b3424031
private theorem box11135_9_gram19_checked : box11135_9_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_9_gram19_run (by decide +kernel)

private def box11135_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_9_gram20_run0 : Option (Grid 12) := box11135_9_gram20_run0Rows.map Grid.ofRows
private theorem box11135_9_gram20_run0_eq : (box11135_9_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_9_gram20_run0 := by decide +kernel

private theorem box11135_9_gram20_run : box11135_9_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_9_gram20_run0 :=
  box11135_9_gram20_run0_eq

def box11135_9_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11135_9_gram20_checked : box11135_9_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram20_run (by decide +kernel)

def box11135_9_gram18 : Tree 12 := .split 12 0xb4a7ba63b398b9a7ba63b398b9a7a9649364ba637463a643 3 4 (35475193167711) box11135_9_gram19 box11135_9_gram20
private theorem box11135_9_gram18_checked : box11135_9_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram18_run box11135_9_gram18_left_eq box11135_9_gram18_right_eq box11135_9_gram19_checked box11135_9_gram20_checked

private def box11135_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram17_right.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b253627132b27121303210849686946194b18374637263a9439143916221308496b3869364536432647083b07387638463546381637063a6439243536286316031))).map Grid.toRows)
private def box11135_9_gram21_run0 : Option (Grid 12) := box11135_9_gram21_run0Rows.map Grid.ofRows
private theorem box11135_9_gram21_run0_eq : (box11135_9_gram17_right.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b253627132b27121303210849686946194b18374637263a9439143916221308496b3869364536432647083b07387638463546381637063a6439243536286316031)) = box11135_9_gram21_run0 := by decide +kernel

private def box11135_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run0.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b2))).map Grid.toRows)
private def box11135_9_gram21_run32 : Option (Grid 12) := box11135_9_gram21_run32Rows.map Grid.ofRows
private theorem box11135_9_gram21_run32_eq : (box11135_9_gram21_run0.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b2)) = box11135_9_gram21_run32 := by decide +kernel

private def box11135_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run32.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142))).map Grid.toRows)
private def box11135_9_gram21_run64 : Option (Grid 12) := box11135_9_gram21_run64Rows.map Grid.ofRows
private theorem box11135_9_gram21_run64_eq : (box11135_9_gram21_run32.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142)) = box11135_9_gram21_run64 := by decide +kernel

private def box11135_9_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run64.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a3))).map Grid.toRows)
private def box11135_9_gram21_run96 : Option (Grid 12) := box11135_9_gram21_run96Rows.map Grid.ofRows
private theorem box11135_9_gram21_run96_eq : (box11135_9_gram21_run64.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a3)) = box11135_9_gram21_run96 := by decide +kernel

private def box11135_9_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run96.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b6))).map Grid.toRows)
private def box11135_9_gram21_run128 : Option (Grid 12) := box11135_9_gram21_run128Rows.map Grid.ofRows
private theorem box11135_9_gram21_run128_eq : (box11135_9_gram21_run96.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b6)) = box11135_9_gram21_run128 := by decide +kernel

private def box11135_9_gram21_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run128.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b4215321879021303210))).map Grid.toRows)
private def box11135_9_gram21_run160 : Option (Grid 12) := box11135_9_gram21_run160Rows.map Grid.ofRows
private theorem box11135_9_gram21_run160_eq : (box11135_9_gram21_run128.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b4215321879021303210)) = box11135_9_gram21_run160 := by decide +kernel

private def box11135_9_gram21_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram21_run160.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098))).map Grid.toRows)
private def box11135_9_gram21_run192 : Option (Grid 12) := box11135_9_gram21_run192Rows.map Grid.ofRows
private theorem box11135_9_gram21_run192_eq : (box11135_9_gram21_run160.bind (run row11135Orientation.signs 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098)) = box11135_9_gram21_run192 := by decide +kernel

private theorem box11135_9_gram21_run : box11135_9_gram17_right.bind (run row11135Orientation.signs 224 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b253627132b27121303210849686946194b18374637263a9439143916221308496b3869364536432647083b07387638463546381637063a6439243536286316031) = box11135_9_gram21_run192 :=
  run_from_eq row11135Orientation.signs 32 192 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b253627132b27121303210849686946194b18374637263a9439143916221308496b3869364536432647083b07387638463546381637063a6439243536286316031 box11135_9_gram21_run0_eq (run_from_eq row11135Orientation.signs 32 160 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b2 box11135_9_gram21_run32_eq (run_from_eq row11135Orientation.signs 32 128 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142 box11135_9_gram21_run64_eq (run_from_eq row11135Orientation.signs 32 96 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a3 box11135_9_gram21_run96_eq (run_from_eq row11135Orientation.signs 32 64 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b6 box11135_9_gram21_run128_eq (run_from_eq row11135Orientation.signs 32 32 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b4215321879021303210 box11135_9_gram21_run160_eq (box11135_9_gram21_run192_eq))))))

def box11135_9_gram21 : Tree 12 := .close 224 0x21b7b18672b5b1a575b461a486946194b25454a342a3a673914384b254b2b4a274a271a2ba52a3425342a142743272b1b271ba217521b42182b093b8b198b098a3b7a1b7b9a7b6a78496a2b5b3a553b48694b25454a3827372634263a943a243914351b2ba52b452b152b0525342a1425142b271ba21b421532187902130321093b890b8b198a1b751b68496a2b550b48694ba64b25454a37263a24390729162b152b052b3425342a14251427132b2716521b42121303210b198b9a7b4a751b68496a2b5b26550b48694ba6454a3726342637063924391625342b1425142b04274327132b2716521b42121303210b198b098b9a7b4a78496b2658694ba6454a37263426391629062b0525342b142514250427432713260324032b2716521b42121303210b198b9a7b4a78496b986b2658694ba6454a37263426353629162b142514274326521b42121303210b4a78496b265869454a3b4834263b06365b2ba725362514274326032b271213032108496b2658694926454a372634263a24365b253627132b27121303210849686946194b18374637263a9439143916221308496b3869364536432647083b07387638463546381637063a6439243536286316031
private theorem box11135_9_gram21_checked : box11135_9_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram21_run (by decide +kernel)

def box11135_9_gram17 : Tree 12 := .split 13 0x321074322130321021303210a6947263a9432130936432644031 3 6 (128953255167819) box11135_9_gram18 box11135_9_gram21
private theorem box11135_9_gram17_checked : box11135_9_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram17_run box11135_9_gram17_left_eq box11135_9_gram17_right_eq box11135_9_gram18_checked box11135_9_gram21_checked

private def box11135_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_9_gram22_run0 : Option (Grid 12) := box11135_9_gram22_run0Rows.map Grid.ofRows
private theorem box11135_9_gram22_run0_eq : (box11135_9_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_9_gram22_run0 := by decide +kernel

private theorem box11135_9_gram22_run : box11135_9_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_9_gram22_run0 :=
  box11135_9_gram22_run0_eq

def box11135_9_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11135_9_gram22_checked : box11135_9_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram22_run (by decide +kernel)

def box11135_9_gram16 : Tree 12 := .split 0 0x0 3 4 (47632979473509) box11135_9_gram17 box11135_9_gram22
private theorem box11135_9_gram16_checked : box11135_9_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram16_run box11135_9_gram16_left_eq box11135_9_gram16_right_eq box11135_9_gram17_checked box11135_9_gram22_checked

private def box11135_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram15_right.bind (run row11135Orientation.signs 32 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264ba93b1837463a9436582916292418241823140317421432161302130b4988496b986b3868694639493643264608384637263426391638163a643436232616031))).map Grid.toRows)
private def box11135_9_gram23_run0 : Option (Grid 12) := box11135_9_gram23_run0Rows.map Grid.ofRows
private theorem box11135_9_gram23_run0_eq : (box11135_9_gram15_right.bind (run row11135Orientation.signs 32 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264ba93b1837463a9436582916292418241823140317421432161302130b4988496b986b3868694639493643264608384637263426391638163a643436232616031)) = box11135_9_gram23_run0 := by decide +kernel

private def box11135_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram23_run0.bind (run row11135Orientation.signs 24 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264))).map Grid.toRows)
private def box11135_9_gram23_run32 : Option (Grid 12) := box11135_9_gram23_run32Rows.map Grid.ofRows
private theorem box11135_9_gram23_run32_eq : (box11135_9_gram23_run0.bind (run row11135Orientation.signs 24 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264)) = box11135_9_gram23_run32 := by decide +kernel

private theorem box11135_9_gram23_run : box11135_9_gram15_right.bind (run row11135Orientation.signs 56 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264ba93b1837463a9436582916292418241823140317421432161302130b4988496b986b3868694639493643264608384637263426391638163a643436232616031) = box11135_9_gram23_run32 :=
  run_from_eq row11135Orientation.signs 32 24 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264ba93b1837463a9436582916292418241823140317421432161302130b4988496b986b3868694639493643264608384637263426391638163a643436232616031 box11135_9_gram23_run0_eq (box11135_9_gram23_run32_eq)

def box11135_9_gram23 : Tree 12 := .close 56 0x21b6b186b2a5869481946194ba649164a243436291626132b421423021303210b4a78496b186b2658694619491843264ba93b1837463a9436582916292418241823140317421432161302130b4988496b986b3868694639493643264608384637263426391638163a643436232616031
private theorem box11135_9_gram23_checked : box11135_9_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram23_run (by decide +kernel)

def box11135_9_gram15 : Tree 12 := .split 9 0x726132102130321021303210213063943264 3 6 (142210737712276) box11135_9_gram16 box11135_9_gram23
private theorem box11135_9_gram15_checked : box11135_9_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_9_gram15_run box11135_9_gram15_left_eq box11135_9_gram15_right_eq box11135_9_gram16_checked box11135_9_gram23_checked

private def box11135_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_9_gram14_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_9_gram24_run0 : Option (Grid 12) := box11135_9_gram24_run0Rows.map Grid.ofRows
private theorem box11135_9_gram24_run0_eq : (box11135_9_gram14_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_9_gram24_run0 := by decide +kernel

private theorem box11135_9_gram24_run : box11135_9_gram14_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_9_gram24_run0 :=
  box11135_9_gram24_run0_eq

def box11135_9_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11135_9_gram24_checked : box11135_9_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_9_gram24_run (by decide +kernel)

def box11135_9_gram14 : Tree 12 := .split 3 0x849643618631 3 4 (71948552085105) box11135_9_gram15 box11135_9_gram24
private theorem box11135_9_gram14_checked : box11135_9_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_9_gram14_run box11135_9_gram14_left_eq box11135_9_gram14_right_eq box11135_9_gram15_checked box11135_9_gram24_checked

def box11135_9_gram0 : Tree 12 := .split 5 0x65b2b26565b2b26585b6 3 6 (115695772623362) box11135_9_gram1 box11135_9_gram14
private theorem box11135_9_gram0_checked : box11135_9_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_9_start = true :=
  Tree.checkToFrom_split_eq box11135_9_gram0_run box11135_9_gram0_left_eq box11135_9_gram0_right_eq box11135_9_gram1_checked box11135_9_gram14_checked

def box11135_9 : CoherenceTree 12 := .box box11135_9_gram0

theorem box11135_9_checked : box11135_9.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11135_9_gram0)
    box11135_9_start_eq box11135_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
