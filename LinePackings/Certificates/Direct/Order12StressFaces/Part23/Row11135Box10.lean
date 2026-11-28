module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11135_10_start : Option (Grid 12) := box11135_10_startRows.map Grid.ofRows
private theorem box11135_10_start_eq : (some (angleStart row11135Pattern row11135Cuts (207482242207841, 207851678114774))) = box11135_10_start := by decide +kernel

private def box11135_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_start.bind (run row11135Orientation.signs 3 0xb26565b285b6))).map Grid.toRows)
private def box11135_10_gram0_run0 : Option (Grid 12) := box11135_10_gram0_run0Rows.map Grid.ofRows
private theorem box11135_10_gram0_run0_eq : (box11135_10_start.bind (run row11135Orientation.signs 3 0xb26565b285b6)) = box11135_10_gram0_run0 := by decide +kernel

private theorem box11135_10_gram0_run : box11135_10_start.bind (run row11135Orientation.signs 3 0xb26565b285b6) = box11135_10_gram0_run0 :=
  box11135_10_gram0_run0_eq

private def box11135_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram0_run0 0 0 3 6 (115389712129571) false).map Grid.toRows)
private def box11135_10_gram0_left : Option (Grid 12) := box11135_10_gram0_leftRows.map Grid.ofRows
private theorem box11135_10_gram0_left_eq : splitChild? row11135Orientation.signs box11135_10_gram0_run0 0 0 3 6 (115389712129571) false = box11135_10_gram0_left := by decide +kernel

private def box11135_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram0_run0 0 0 3 6 (115389712129571) true).map Grid.toRows)
private def box11135_10_gram0_right : Option (Grid 12) := box11135_10_gram0_rightRows.map Grid.ofRows
private theorem box11135_10_gram0_right_eq : splitChild? row11135Orientation.signs box11135_10_gram0_run0 0 0 3 6 (115389712129571) true = box11135_10_gram0_right := by decide +kernel

private theorem box11135_10_gram1_run : box11135_10_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_10_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_10_gram0_left

private def box11135_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram0_left 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11135_10_gram1_left : Option (Grid 12) := box11135_10_gram1_leftRows.map Grid.ofRows
private theorem box11135_10_gram1_left_eq : splitChild? row11135Orientation.signs box11135_10_gram0_left 0 0 3 4 (103659857800506) false = box11135_10_gram1_left := by decide +kernel

private def box11135_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram0_left 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11135_10_gram1_right : Option (Grid 12) := box11135_10_gram1_rightRows.map Grid.ofRows
private theorem box11135_10_gram1_right_eq : splitChild? row11135Orientation.signs box11135_10_gram0_left 0 0 3 4 (103659857800506) true = box11135_10_gram1_right := by decide +kernel

private theorem box11135_10_gram2_run : box11135_10_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_10_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_10_gram1_left

private def box11135_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram1_left 0 0 3 6 (71993946264956) false).map Grid.toRows)
private def box11135_10_gram2_left : Option (Grid 12) := box11135_10_gram2_leftRows.map Grid.ofRows
private theorem box11135_10_gram2_left_eq : splitChild? row11135Orientation.signs box11135_10_gram1_left 0 0 3 6 (71993946264956) false = box11135_10_gram2_left := by decide +kernel

private def box11135_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram1_left 0 0 3 6 (71993946264956) true).map Grid.toRows)
private def box11135_10_gram2_right : Option (Grid 12) := box11135_10_gram2_rightRows.map Grid.ofRows
private theorem box11135_10_gram2_right_eq : splitChild? row11135Orientation.signs box11135_10_gram1_left 0 0 3 6 (71993946264956) true = box11135_10_gram2_right := by decide +kernel

private def box11135_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram2_left.bind (run row11135Orientation.signs 7 0x9463439693b8b9a7b3769364ba63))).map Grid.toRows)
private def box11135_10_gram3_run0 : Option (Grid 12) := box11135_10_gram3_run0Rows.map Grid.ofRows
private theorem box11135_10_gram3_run0_eq : (box11135_10_gram2_left.bind (run row11135Orientation.signs 7 0x9463439693b8b9a7b3769364ba63)) = box11135_10_gram3_run0 := by decide +kernel

private theorem box11135_10_gram3_run : box11135_10_gram2_left.bind (run row11135Orientation.signs 7 0x9463439693b8b9a7b3769364ba63) = box11135_10_gram3_run0 :=
  box11135_10_gram3_run0_eq

def box11135_10_gram3 : Tree 12 := .close 7 0x9463439693b8b9a7b3769364ba63
private theorem box11135_10_gram3_checked : box11135_10_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram3_run (by decide +kernel)

private theorem box11135_10_gram4_run : box11135_10_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_10_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_10_gram2_right

private def box11135_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11135_10_gram4_left : Option (Grid 12) := box11135_10_gram4_leftRows.map Grid.ofRows
private theorem box11135_10_gram4_left_eq : splitChild? row11135Orientation.signs box11135_10_gram2_right 0 0 3 4 (64032788332378) false = box11135_10_gram4_left := by decide +kernel

private def box11135_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11135_10_gram4_right : Option (Grid 12) := box11135_10_gram4_rightRows.map Grid.ofRows
private theorem box11135_10_gram4_right_eq : splitChild? row11135Orientation.signs box11135_10_gram2_right 0 0 3 4 (64032788332378) true = box11135_10_gram4_right := by decide +kernel

private def box11135_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram4_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_10_gram5_run0 : Option (Grid 12) := box11135_10_gram5_run0Rows.map Grid.ofRows
private theorem box11135_10_gram5_run0_eq : (box11135_10_gram4_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_10_gram5_run0 := by decide +kernel

private theorem box11135_10_gram5_run : box11135_10_gram4_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_10_gram5_run0 :=
  box11135_10_gram5_run0_eq

private def box11135_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram5_run0 0 0 3 6 (93691829197263) false).map Grid.toRows)
private def box11135_10_gram5_left : Option (Grid 12) := box11135_10_gram5_leftRows.map Grid.ofRows
private theorem box11135_10_gram5_left_eq : splitChild? row11135Orientation.signs box11135_10_gram5_run0 0 0 3 6 (93691829197263) false = box11135_10_gram5_left := by decide +kernel

private def box11135_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram5_run0 0 0 3 6 (93691829197263) true).map Grid.toRows)
private def box11135_10_gram5_right : Option (Grid 12) := box11135_10_gram5_rightRows.map Grid.ofRows
private theorem box11135_10_gram5_right_eq : splitChild? row11135Orientation.signs box11135_10_gram5_run0 0 0 3 6 (93691829197263) true = box11135_10_gram5_right := by decide +kernel

private def box11135_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643))).map Grid.toRows)
private def box11135_10_gram6_run0 : Option (Grid 12) := box11135_10_gram6_run0Rows.map Grid.ofRows
private theorem box11135_10_gram6_run0_eq : (box11135_10_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643)) = box11135_10_gram6_run0 := by decide +kernel

private theorem box11135_10_gram6_run : box11135_10_gram5_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643) = box11135_10_gram6_run0 :=
  box11135_10_gram6_run0_eq

def box11135_10_gram6 : Tree 12 := .close 6 0x946393b8b9a7b3a6ba63a643
private theorem box11135_10_gram6_checked : box11135_10_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram6_run (by decide +kernel)

private def box11135_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram5_right.bind (run row11135Orientation.signs 6 0xb496ba63b9a7b386ba63a643))).map Grid.toRows)
private def box11135_10_gram7_run0 : Option (Grid 12) := box11135_10_gram7_run0Rows.map Grid.ofRows
private theorem box11135_10_gram7_run0_eq : (box11135_10_gram5_right.bind (run row11135Orientation.signs 6 0xb496ba63b9a7b386ba63a643)) = box11135_10_gram7_run0 := by decide +kernel

private theorem box11135_10_gram7_run : box11135_10_gram5_right.bind (run row11135Orientation.signs 6 0xb496ba63b9a7b386ba63a643) = box11135_10_gram7_run0 :=
  box11135_10_gram7_run0_eq

private def box11135_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram7_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11135_10_gram7_left : Option (Grid 12) := box11135_10_gram7_leftRows.map Grid.ofRows
private theorem box11135_10_gram7_left_eq : splitChild? row11135Orientation.signs box11135_10_gram7_run0 0 0 3 4 (44219253598314) false = box11135_10_gram7_left := by decide +kernel

private def box11135_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram7_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11135_10_gram7_right : Option (Grid 12) := box11135_10_gram7_rightRows.map Grid.ofRows
private theorem box11135_10_gram7_right_eq : splitChild? row11135Orientation.signs box11135_10_gram7_run0 0 0 3 4 (44219253598314) true = box11135_10_gram7_right := by decide +kernel

private def box11135_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram7_left.bind (run row11135Orientation.signs 15 0xba64a6b3b4a3ba63b463b4323240b398b9a7b3a6a9649364ba63a6434031))).map Grid.toRows)
private def box11135_10_gram8_run0 : Option (Grid 12) := box11135_10_gram8_run0Rows.map Grid.ofRows
private theorem box11135_10_gram8_run0_eq : (box11135_10_gram7_left.bind (run row11135Orientation.signs 15 0xba64a6b3b4a3ba63b463b4323240b398b9a7b3a6a9649364ba63a6434031)) = box11135_10_gram8_run0 := by decide +kernel

private theorem box11135_10_gram8_run : box11135_10_gram7_left.bind (run row11135Orientation.signs 15 0xba64a6b3b4a3ba63b463b4323240b398b9a7b3a6a9649364ba63a6434031) = box11135_10_gram8_run0 :=
  box11135_10_gram8_run0_eq

def box11135_10_gram8 : Tree 12 := .close 15 0xba64a6b3b4a3ba63b463b4323240b398b9a7b3a6a9649364ba63a6434031
private theorem box11135_10_gram8_checked : box11135_10_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram8_run (by decide +kernel)

private def box11135_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram7_right.bind (run row11135Orientation.signs 21 0x63b2b342b632b398b9a7b6a7b4a732b6b2a5ba637463b263a243324074a9b398b9a7a9649364a6434031))).map Grid.toRows)
private def box11135_10_gram9_run0 : Option (Grid 12) := box11135_10_gram9_run0Rows.map Grid.ofRows
private theorem box11135_10_gram9_run0_eq : (box11135_10_gram7_right.bind (run row11135Orientation.signs 21 0x63b2b342b632b398b9a7b6a7b4a732b6b2a5ba637463b263a243324074a9b398b9a7a9649364a6434031)) = box11135_10_gram9_run0 := by decide +kernel

private theorem box11135_10_gram9_run : box11135_10_gram7_right.bind (run row11135Orientation.signs 21 0x63b2b342b632b398b9a7b6a7b4a732b6b2a5ba637463b263a243324074a9b398b9a7a9649364a6434031) = box11135_10_gram9_run0 :=
  box11135_10_gram9_run0_eq

def box11135_10_gram9 : Tree 12 := .close 21 0x63b2b342b632b398b9a7b6a7b4a732b6b2a5ba637463b263a243324074a9b398b9a7a9649364a6434031
private theorem box11135_10_gram9_checked : box11135_10_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram9_run (by decide +kernel)

def box11135_10_gram7 : Tree 12 := .split 6 0xb496ba63b9a7b386ba63a643 3 4 (44219253598314) box11135_10_gram8 box11135_10_gram9
private theorem box11135_10_gram7_checked : box11135_10_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_10_gram7_run box11135_10_gram7_left_eq box11135_10_gram7_right_eq box11135_10_gram8_checked box11135_10_gram9_checked

def box11135_10_gram5 : Tree 12 := .split 1 0x3210 3 6 (93691829197263) box11135_10_gram6 box11135_10_gram7
private theorem box11135_10_gram5_checked : box11135_10_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram5_run box11135_10_gram5_left_eq box11135_10_gram5_right_eq box11135_10_gram6_checked box11135_10_gram7_checked

private def box11135_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram4_right.bind (run row11135Orientation.signs 10 0x3240b376926442639243536232409364a6434031))).map Grid.toRows)
private def box11135_10_gram10_run0 : Option (Grid 12) := box11135_10_gram10_run0Rows.map Grid.ofRows
private theorem box11135_10_gram10_run0_eq : (box11135_10_gram4_right.bind (run row11135Orientation.signs 10 0x3240b376926442639243536232409364a6434031)) = box11135_10_gram10_run0 := by decide +kernel

private theorem box11135_10_gram10_run : box11135_10_gram4_right.bind (run row11135Orientation.signs 10 0x3240b376926442639243536232409364a6434031) = box11135_10_gram10_run0 :=
  box11135_10_gram10_run0_eq

private def box11135_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram10_run0 0 0 3 6 (93266140414887) false).map Grid.toRows)
private def box11135_10_gram10_left : Option (Grid 12) := box11135_10_gram10_leftRows.map Grid.ofRows
private theorem box11135_10_gram10_left_eq : splitChild? row11135Orientation.signs box11135_10_gram10_run0 0 0 3 6 (93266140414887) false = box11135_10_gram10_left := by decide +kernel

private def box11135_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram10_run0 0 0 3 6 (93266140414887) true).map Grid.toRows)
private def box11135_10_gram10_right : Option (Grid 12) := box11135_10_gram10_rightRows.map Grid.ofRows
private theorem box11135_10_gram10_right_eq : splitChild? row11135Orientation.signs box11135_10_gram10_run0 0 0 3 6 (93266140414887) true = box11135_10_gram10_right := by decide +kernel

private def box11135_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram10_left.bind (run row11135Orientation.signs 20 0xa2b3a243a3b2b398b9a7a2b5b265ba63b26393626532324053b8b398b9a7b3769264ba6342639362))).map Grid.toRows)
private def box11135_10_gram11_run0 : Option (Grid 12) := box11135_10_gram11_run0Rows.map Grid.ofRows
private theorem box11135_10_gram11_run0_eq : (box11135_10_gram10_left.bind (run row11135Orientation.signs 20 0xa2b3a243a3b2b398b9a7a2b5b265ba63b26393626532324053b8b398b9a7b3769264ba6342639362)) = box11135_10_gram11_run0 := by decide +kernel

private theorem box11135_10_gram11_run : box11135_10_gram10_left.bind (run row11135Orientation.signs 20 0xa2b3a243a3b2b398b9a7a2b5b265ba63b26393626532324053b8b398b9a7b3769264ba6342639362) = box11135_10_gram11_run0 :=
  box11135_10_gram11_run0_eq

def box11135_10_gram11 : Tree 12 := .close 20 0xa2b3a243a3b2b398b9a7a2b5b265ba63b26393626532324053b8b398b9a7b3769264ba6342639362
private theorem box11135_10_gram11_checked : box11135_10_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram11_run (by decide +kernel)

private def box11135_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11135_10_gram12_run0 : Option (Grid 12) := box11135_10_gram12_run0Rows.map Grid.ofRows
private theorem box11135_10_gram12_run0_eq : (box11135_10_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362)) = box11135_10_gram12_run0 := by decide +kernel

private theorem box11135_10_gram12_run : box11135_10_gram10_right.bind (run row11135Orientation.signs 4 0x3120326421434362) = box11135_10_gram12_run0 :=
  box11135_10_gram12_run0_eq

def box11135_10_gram12 : Tree 12 := .close 4 0x3120326421434362
private theorem box11135_10_gram12_checked : box11135_10_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram12_run (by decide +kernel)

def box11135_10_gram10 : Tree 12 := .split 10 0x3240b376926442639243536232409364a6434031 3 6 (93266140414887) box11135_10_gram11 box11135_10_gram12
private theorem box11135_10_gram10_checked : box11135_10_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11135_10_gram10_run box11135_10_gram10_left_eq box11135_10_gram10_right_eq box11135_10_gram11_checked box11135_10_gram12_checked

def box11135_10_gram4 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11135_10_gram5 box11135_10_gram10
private theorem box11135_10_gram4_checked : box11135_10_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_10_gram4_run box11135_10_gram4_left_eq box11135_10_gram4_right_eq box11135_10_gram5_checked box11135_10_gram10_checked

def box11135_10_gram2 : Tree 12 := .split 0 0x0 3 6 (71993946264956) box11135_10_gram3 box11135_10_gram4
private theorem box11135_10_gram2_checked : box11135_10_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram2_run box11135_10_gram2_left_eq box11135_10_gram2_right_eq box11135_10_gram3_checked box11135_10_gram4_checked

private def box11135_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_10_gram13_run0 : Option (Grid 12) := box11135_10_gram13_run0Rows.map Grid.ofRows
private theorem box11135_10_gram13_run0_eq : (box11135_10_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_10_gram13_run0 := by decide +kernel

private theorem box11135_10_gram13_run : box11135_10_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_10_gram13_run0 :=
  box11135_10_gram13_run0_eq

def box11135_10_gram13 : Tree 12 := .close 1 0x3041
private theorem box11135_10_gram13_checked : box11135_10_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram13_run (by decide +kernel)

def box11135_10_gram1 : Tree 12 := .split 0 0x0 3 4 (103659857800506) box11135_10_gram2 box11135_10_gram13
private theorem box11135_10_gram1_checked : box11135_10_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram1_run box11135_10_gram1_left_eq box11135_10_gram1_right_eq box11135_10_gram2_checked box11135_10_gram13_checked

private def box11135_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361))).map Grid.toRows)
private def box11135_10_gram14_run0 : Option (Grid 12) := box11135_10_gram14_run0Rows.map Grid.ofRows
private theorem box11135_10_gram14_run0_eq : (box11135_10_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361)) = box11135_10_gram14_run0 := by decide +kernel

private theorem box11135_10_gram14_run : box11135_10_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361) = box11135_10_gram14_run0 :=
  box11135_10_gram14_run0_eq

private def box11135_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram14_run0 0 0 3 4 (71228758250905) false).map Grid.toRows)
private def box11135_10_gram14_left : Option (Grid 12) := box11135_10_gram14_leftRows.map Grid.ofRows
private theorem box11135_10_gram14_left_eq : splitChild? row11135Orientation.signs box11135_10_gram14_run0 0 0 3 4 (71228758250905) false = box11135_10_gram14_left := by decide +kernel

private def box11135_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram14_run0 0 0 3 4 (71228758250905) true).map Grid.toRows)
private def box11135_10_gram14_right : Option (Grid 12) := box11135_10_gram14_rightRows.map Grid.ofRows
private theorem box11135_10_gram14_right_eq : splitChild? row11135Orientation.signs box11135_10_gram14_run0 0 0 3 4 (71228758250905) true = box11135_10_gram14_right := by decide +kernel

private def box11135_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram14_left.bind (run row11135Orientation.signs 7 0x3210213032107261213063943264))).map Grid.toRows)
private def box11135_10_gram15_run0 : Option (Grid 12) := box11135_10_gram15_run0Rows.map Grid.ofRows
private theorem box11135_10_gram15_run0_eq : (box11135_10_gram14_left.bind (run row11135Orientation.signs 7 0x3210213032107261213063943264)) = box11135_10_gram15_run0 := by decide +kernel

private theorem box11135_10_gram15_run : box11135_10_gram14_left.bind (run row11135Orientation.signs 7 0x3210213032107261213063943264) = box11135_10_gram15_run0 :=
  box11135_10_gram15_run0_eq

private def box11135_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram15_run0 0 0 3 6 (141093877007382) false).map Grid.toRows)
private def box11135_10_gram15_left : Option (Grid 12) := box11135_10_gram15_leftRows.map Grid.ofRows
private theorem box11135_10_gram15_left_eq : splitChild? row11135Orientation.signs box11135_10_gram15_run0 0 0 3 6 (141093877007382) false = box11135_10_gram15_left := by decide +kernel

private def box11135_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram15_run0 0 0 3 6 (141093877007382) true).map Grid.toRows)
private def box11135_10_gram15_right : Option (Grid 12) := box11135_10_gram15_rightRows.map Grid.ofRows
private theorem box11135_10_gram15_right_eq : splitChild? row11135Orientation.signs box11135_10_gram15_run0 0 0 3 6 (141093877007382) true = box11135_10_gram15_right := by decide +kernel

private theorem box11135_10_gram16_run : box11135_10_gram15_left.bind (run row11135Orientation.signs 0 0x0) = box11135_10_gram15_left :=
  run_from_zero row11135Orientation.signs 0 box11135_10_gram15_left

private def box11135_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram15_left 0 0 3 4 (47817238557577) false).map Grid.toRows)
private def box11135_10_gram16_left : Option (Grid 12) := box11135_10_gram16_leftRows.map Grid.ofRows
private theorem box11135_10_gram16_left_eq : splitChild? row11135Orientation.signs box11135_10_gram15_left 0 0 3 4 (47817238557577) false = box11135_10_gram16_left := by decide +kernel

private def box11135_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram15_left 0 0 3 4 (47817238557577) true).map Grid.toRows)
private def box11135_10_gram16_right : Option (Grid 12) := box11135_10_gram16_rightRows.map Grid.ofRows
private theorem box11135_10_gram16_right_eq : splitChild? row11135Orientation.signs box11135_10_gram15_left 0 0 3 4 (47817238557577) true = box11135_10_gram16_right := by decide +kernel

private def box11135_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram16_left.bind (run row11135Orientation.signs 8 0x74323210726321303210213093643264))).map Grid.toRows)
private def box11135_10_gram17_run0 : Option (Grid 12) := box11135_10_gram17_run0Rows.map Grid.ofRows
private theorem box11135_10_gram17_run0_eq : (box11135_10_gram16_left.bind (run row11135Orientation.signs 8 0x74323210726321303210213093643264)) = box11135_10_gram17_run0 := by decide +kernel

private theorem box11135_10_gram17_run : box11135_10_gram16_left.bind (run row11135Orientation.signs 8 0x74323210726321303210213093643264) = box11135_10_gram17_run0 :=
  box11135_10_gram17_run0_eq

private def box11135_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram17_run0 0 0 3 6 (128241794568476) false).map Grid.toRows)
private def box11135_10_gram17_left : Option (Grid 12) := box11135_10_gram17_leftRows.map Grid.ofRows
private theorem box11135_10_gram17_left_eq : splitChild? row11135Orientation.signs box11135_10_gram17_run0 0 0 3 6 (128241794568476) false = box11135_10_gram17_left := by decide +kernel

private def box11135_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram17_run0 0 0 3 6 (128241794568476) true).map Grid.toRows)
private def box11135_10_gram17_right : Option (Grid 12) := box11135_10_gram17_rightRows.map Grid.ofRows
private theorem box11135_10_gram17_right_eq : splitChild? row11135Orientation.signs box11135_10_gram17_run0 0 0 3 6 (128241794568476) true = box11135_10_gram17_right := by decide +kernel

private def box11135_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram17_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643))).map Grid.toRows)
private def box11135_10_gram18_run0 : Option (Grid 12) := box11135_10_gram18_run0Rows.map Grid.ofRows
private theorem box11135_10_gram18_run0_eq : (box11135_10_gram17_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643)) = box11135_10_gram18_run0 := by decide +kernel

private theorem box11135_10_gram18_run : box11135_10_gram17_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643) = box11135_10_gram18_run0 :=
  box11135_10_gram18_run0_eq

private def box11135_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram18_run0 0 0 3 4 (36111478710913) false).map Grid.toRows)
private def box11135_10_gram18_left : Option (Grid 12) := box11135_10_gram18_leftRows.map Grid.ofRows
private theorem box11135_10_gram18_left_eq : splitChild? row11135Orientation.signs box11135_10_gram18_run0 0 0 3 4 (36111478710913) false = box11135_10_gram18_left := by decide +kernel

private def box11135_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram18_run0 0 0 3 4 (36111478710913) true).map Grid.toRows)
private def box11135_10_gram18_right : Option (Grid 12) := box11135_10_gram18_rightRows.map Grid.ofRows
private theorem box11135_10_gram18_right_eq : splitChild? row11135Orientation.signs box11135_10_gram18_run0 0 0 3 4 (36111478710913) true = box11135_10_gram18_right := by decide +kernel

private def box11135_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram18_left.bind (run row11135Orientation.signs 16 0xb2a5ba63b243a243b398a3b7b9a7b4a7b3a6a2b5a9649364ba637463a643b243))).map Grid.toRows)
private def box11135_10_gram19_run0 : Option (Grid 12) := box11135_10_gram19_run0Rows.map Grid.ofRows
private theorem box11135_10_gram19_run0_eq : (box11135_10_gram18_left.bind (run row11135Orientation.signs 16 0xb2a5ba63b243a243b398a3b7b9a7b4a7b3a6a2b5a9649364ba637463a643b243)) = box11135_10_gram19_run0 := by decide +kernel

private theorem box11135_10_gram19_run : box11135_10_gram18_left.bind (run row11135Orientation.signs 16 0xb2a5ba63b243a243b398a3b7b9a7b4a7b3a6a2b5a9649364ba637463a643b243) = box11135_10_gram19_run0 :=
  box11135_10_gram19_run0_eq

def box11135_10_gram19 : Tree 12 := .close 16 0xb2a5ba63b243a243b398a3b7b9a7b4a7b3a6a2b5a9649364ba637463a643b243
private theorem box11135_10_gram19_checked : box11135_10_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram19_run (by decide +kernel)

private def box11135_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_10_gram20_run0 : Option (Grid 12) := box11135_10_gram20_run0Rows.map Grid.ofRows
private theorem box11135_10_gram20_run0_eq : (box11135_10_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_10_gram20_run0 := by decide +kernel

private theorem box11135_10_gram20_run : box11135_10_gram18_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_10_gram20_run0 :=
  box11135_10_gram20_run0_eq

def box11135_10_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11135_10_gram20_checked : box11135_10_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram20_run (by decide +kernel)

def box11135_10_gram18 : Tree 12 := .split 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643 3 4 (36111478710913) box11135_10_gram19 box11135_10_gram20
private theorem box11135_10_gram18_checked : box11135_10_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram18_run box11135_10_gram18_left_eq box11135_10_gram18_right_eq box11135_10_gram19_checked box11135_10_gram20_checked

private def box11135_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram17_right.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b48354637263426365b27132b27121303210b4a7849686946194b183ba6374637263a94391439162742121308496b38693645364326484638163a643924353628631))).map Grid.toRows)
private def box11135_10_gram21_run0 : Option (Grid 12) := box11135_10_gram21_run0Rows.map Grid.ofRows
private theorem box11135_10_gram21_run0_eq : (box11135_10_gram17_right.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b48354637263426365b27132b27121303210b4a7849686946194b183ba6374637263a94391439162742121308496b38693645364326484638163a643924353628631)) = box11135_10_gram21_run0 := by decide +kernel

private def box11135_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_run0.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b483))).map Grid.toRows)
private def box11135_10_gram21_run32 : Option (Grid 12) := box11135_10_gram21_run32Rows.map Grid.ofRows
private theorem box11135_10_gram21_run32_eq : (box11135_10_gram21_run0.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b483)) = box11135_10_gram21_run32 := by decide +kernel

private def box11135_10_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_run32.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba64))).map Grid.toRows)
private def box11135_10_gram21_run64 : Option (Grid 12) := box11135_10_gram21_run64Rows.map Grid.ofRows
private theorem box11135_10_gram21_run64_eq : (box11135_10_gram21_run32.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba64)) = box11135_10_gram21_run64 := by decide +kernel

private def box11135_10_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_run64.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198))).map Grid.toRows)
private def box11135_10_gram21_run96 : Option (Grid 12) := box11135_10_gram21_run96Rows.map Grid.ofRows
private theorem box11135_10_gram21_run96_eq : (box11135_10_gram21_run64.bind (run row11135Orientation.signs 32 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198)) = box11135_10_gram21_run96 := by decide +kernel

private def box11135_10_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_run96.bind (run row11135Orientation.signs 6 0xb198a1b7b9a7a2b5b2a59764))).map Grid.toRows)
private def box11135_10_gram21_run128 : Option (Grid 12) := box11135_10_gram21_run128Rows.map Grid.ofRows
private theorem box11135_10_gram21_run128_eq : (box11135_10_gram21_run96.bind (run row11135Orientation.signs 6 0xb198a1b7b9a7a2b5b2a59764)) = box11135_10_gram21_run128 := by decide +kernel

private theorem box11135_10_gram21_run : box11135_10_gram17_right.bind (run row11135Orientation.signs 134 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b48354637263426365b27132b27121303210b4a7849686946194b183ba6374637263a94391439162742121308496b38693645364326484638163a643924353628631) = box11135_10_gram21_run128 :=
  run_from_eq row11135Orientation.signs 32 102 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b48354637263426365b27132b27121303210b4a7849686946194b183ba6374637263a94391439162742121308496b38693645364326484638163a643924353628631 box11135_10_gram21_run0_eq (run_from_eq row11135Orientation.signs 32 70 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b483 box11135_10_gram21_run32_eq (run_from_eq row11135Orientation.signs 32 38 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba64 box11135_10_gram21_run64_eq (run_from_eq row11135Orientation.signs 32 6 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198 box11135_10_gram21_run96_eq (box11135_10_gram21_run128_eq))))

private def box11135_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram21_run128 0 0 3 4 (36111478710913) false).map Grid.toRows)
private def box11135_10_gram21_left : Option (Grid 12) := box11135_10_gram21_leftRows.map Grid.ofRows
private theorem box11135_10_gram21_left_eq : splitChild? row11135Orientation.signs box11135_10_gram21_run128 0 0 3 4 (36111478710913) false = box11135_10_gram21_left := by decide +kernel

private def box11135_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_10_gram21_run128 0 0 3 4 (36111478710913) true).map Grid.toRows)
private def box11135_10_gram21_right : Option (Grid 12) := box11135_10_gram21_rightRows.map Grid.ofRows
private theorem box11135_10_gram21_right_eq : splitChild? row11135Orientation.signs box11135_10_gram21_run128 0 0 3 4 (36111478710913) true = box11135_10_gram21_right := by decide +kernel

private def box11135_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_left.bind (run row11135Orientation.signs 8 0x32a6a2b53264a673a643a342b271ba21))).map Grid.toRows)
private def box11135_10_gram22_run0 : Option (Grid 12) := box11135_10_gram22_run0Rows.map Grid.ofRows
private theorem box11135_10_gram22_run0_eq : (box11135_10_gram21_left.bind (run row11135Orientation.signs 8 0x32a6a2b53264a673a643a342b271ba21)) = box11135_10_gram22_run0 := by decide +kernel

private theorem box11135_10_gram22_run : box11135_10_gram21_left.bind (run row11135Orientation.signs 8 0x32a6a2b53264a673a643a342b271ba21) = box11135_10_gram22_run0 :=
  box11135_10_gram22_run0_eq

def box11135_10_gram22 : Tree 12 := .close 8 0x32a6a2b53264a673a643a342b271ba21
private theorem box11135_10_gram22_checked : box11135_10_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11135_10_gram22_run (by decide +kernel)

private def box11135_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram21_right.bind (run row11135Orientation.signs 3 0x403232414031))).map Grid.toRows)
private def box11135_10_gram23_run0 : Option (Grid 12) := box11135_10_gram23_run0Rows.map Grid.ofRows
private theorem box11135_10_gram23_run0_eq : (box11135_10_gram21_right.bind (run row11135Orientation.signs 3 0x403232414031)) = box11135_10_gram23_run0 := by decide +kernel

private theorem box11135_10_gram23_run : box11135_10_gram21_right.bind (run row11135Orientation.signs 3 0x403232414031) = box11135_10_gram23_run0 :=
  box11135_10_gram23_run0_eq

def box11135_10_gram23 : Tree 12 := .close 3 0x403232414031
private theorem box11135_10_gram23_checked : box11135_10_gram23.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram23_run (by decide +kernel)

def box11135_10_gram21 : Tree 12 := .split 134 0xb198a1b7b9a7a2b5b2a5976474a2b1a2a142b271ba21a2b5b2657263b1a2a14274327132b271ba21652151b6a2b5b142a142b271ba21a1b7b6a7a2b5b265b142a142b271ba2165213210b198a1b7b9a7b4a7a2b5ba64b142a1425142b271b421b198b9a7b4a7a2b5b265ba6454a372634263a24353629162b142b2716521b42121303210b198b9a7b4a7ba649162b142514274327132b42121303210b198b9a7b4a7ba6454a3b42121303210b4a7b986b265ba647263426365b2536291627432b271b42121303210b265b48354637263426365b27132b27121303210b4a7849686946194b183ba6374637263a94391439162742121308496b38693645364326484638163a643924353628631 3 4 (36111478710913) box11135_10_gram22 box11135_10_gram23
private theorem box11135_10_gram21_checked : box11135_10_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box11135_10_gram21_run box11135_10_gram21_left_eq box11135_10_gram21_right_eq box11135_10_gram22_checked box11135_10_gram23_checked

def box11135_10_gram17 : Tree 12 := .split 8 0x74323210726321303210213093643264 3 6 (128241794568476) box11135_10_gram18 box11135_10_gram21
private theorem box11135_10_gram17_checked : box11135_10_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram17_run box11135_10_gram17_left_eq box11135_10_gram17_right_eq box11135_10_gram18_checked box11135_10_gram21_checked

private def box11135_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_10_gram24_run0 : Option (Grid 12) := box11135_10_gram24_run0Rows.map Grid.ofRows
private theorem box11135_10_gram24_run0_eq : (box11135_10_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_10_gram24_run0 := by decide +kernel

private theorem box11135_10_gram24_run : box11135_10_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_10_gram24_run0 :=
  box11135_10_gram24_run0_eq

def box11135_10_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11135_10_gram24_checked : box11135_10_gram24.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram24_run (by decide +kernel)

def box11135_10_gram16 : Tree 12 := .split 0 0x0 3 4 (47817238557577) box11135_10_gram17 box11135_10_gram24
private theorem box11135_10_gram16_checked : box11135_10_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram16_run box11135_10_gram16_left_eq box11135_10_gram16_right_eq box11135_10_gram17_checked box11135_10_gram24_checked

private def box11135_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram15_right.bind (run row11135Orientation.signs 32 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b421423021303210b4a78496b1868694639461949184ba6432644031b421742143212130b4968496b986b1863264b483b18384637463726391638163a643436232618631))).map Grid.toRows)
private def box11135_10_gram25_run0 : Option (Grid 12) := box11135_10_gram25_run0Rows.map Grid.ofRows
private theorem box11135_10_gram25_run0_eq : (box11135_10_gram15_right.bind (run row11135Orientation.signs 32 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b421423021303210b4a78496b1868694639461949184ba6432644031b421742143212130b4968496b986b1863264b483b18384637463726391638163a643436232618631)) = box11135_10_gram25_run0 := by decide +kernel

private def box11135_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram25_run0.bind (run row11135Orientation.signs 17 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b4214230))).map Grid.toRows)
private def box11135_10_gram25_run32 : Option (Grid 12) := box11135_10_gram25_run32Rows.map Grid.ofRows
private theorem box11135_10_gram25_run32_eq : (box11135_10_gram25_run0.bind (run row11135Orientation.signs 17 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b4214230)) = box11135_10_gram25_run32 := by decide +kernel

private theorem box11135_10_gram25_run : box11135_10_gram15_right.bind (run row11135Orientation.signs 49 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b421423021303210b4a78496b1868694639461949184ba6432644031b421742143212130b4968496b986b1863264b483b18384637463726391638163a643436232618631) = box11135_10_gram25_run32 :=
  run_from_eq row11135Orientation.signs 32 17 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b421423021303210b4a78496b1868694639461949184ba6432644031b421742143212130b4968496b986b1863264b483b18384637463726391638163a643436232618631 box11135_10_gram25_run0_eq (box11135_10_gram25_run32_eq)

def box11135_10_gram25 : Tree 12 := .close 49 0x21b7b186b2a58694819461949184ba647263a24343629162713261329241b421423021303210b4a78496b1868694639461949184ba6432644031b421742143212130b4968496b986b1863264b483b18384637463726391638163a643436232618631
private theorem box11135_10_gram25_checked : box11135_10_gram25.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram25_run (by decide +kernel)

def box11135_10_gram15 : Tree 12 := .split 7 0x3210213032107261213063943264 3 6 (141093877007382) box11135_10_gram16 box11135_10_gram25
private theorem box11135_10_gram15_checked : box11135_10_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_10_gram15_run box11135_10_gram15_left_eq box11135_10_gram15_right_eq box11135_10_gram16_checked box11135_10_gram25_checked

private def box11135_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_10_gram14_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_10_gram26_run0 : Option (Grid 12) := box11135_10_gram26_run0Rows.map Grid.ofRows
private theorem box11135_10_gram26_run0_eq : (box11135_10_gram14_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_10_gram26_run0 := by decide +kernel

private theorem box11135_10_gram26_run : box11135_10_gram14_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_10_gram26_run0 :=
  box11135_10_gram26_run0_eq

def box11135_10_gram26 : Tree 12 := .close 2 0x31203264
private theorem box11135_10_gram26_checked : box11135_10_gram26.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_10_gram26_run (by decide +kernel)

def box11135_10_gram14 : Tree 12 := .split 2 0xb3864361 3 4 (71228758250905) box11135_10_gram15 box11135_10_gram26
private theorem box11135_10_gram14_checked : box11135_10_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_10_gram14_run box11135_10_gram14_left_eq box11135_10_gram14_right_eq box11135_10_gram15_checked box11135_10_gram26_checked

def box11135_10_gram0 : Tree 12 := .split 3 0xb26565b285b6 3 6 (115389712129571) box11135_10_gram1 box11135_10_gram14
private theorem box11135_10_gram0_checked : box11135_10_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_10_start = true :=
  Tree.checkToFrom_split_eq box11135_10_gram0_run box11135_10_gram0_left_eq box11135_10_gram0_right_eq box11135_10_gram1_checked box11135_10_gram14_checked

def box11135_10 : CoherenceTree 12 := .box box11135_10_gram0

theorem box11135_10_checked : box11135_10.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11135_10_gram0)
    box11135_10_start_eq box11135_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
