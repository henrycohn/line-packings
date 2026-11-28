module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11391_2_start : Option (Grid 12) := box11391_2_startRows.map Grid.ofRows
private theorem box11391_2_start_eq : (some (angleStart row11391Pattern row11391Cuts (204526754952379, 204896190859312))) = box11391_2_start := by decide +kernel

private def box11391_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_start.bind (run row11391Orientation.signs 10 0x814343812130a2b6b276a3849384a184b3723270))).map Grid.toRows)
private def box11391_2_gram0_run0 : Option (Grid 12) := box11391_2_gram0_run0Rows.map Grid.ofRows
private theorem box11391_2_gram0_run0_eq : (box11391_2_start.bind (run row11391Orientation.signs 10 0x814343812130a2b6b276a3849384a184b3723270)) = box11391_2_gram0_run0 := by decide +kernel

private theorem box11391_2_gram0_run : box11391_2_start.bind (run row11391Orientation.signs 10 0x814343812130a2b6b276a3849384a184b3723270) = box11391_2_gram0_run0 :=
  box11391_2_gram0_run0_eq

private def box11391_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram0_run0 0 0 5 10 (110324860391599) false).map Grid.toRows)
private def box11391_2_gram0_left : Option (Grid 12) := box11391_2_gram0_leftRows.map Grid.ofRows
private theorem box11391_2_gram0_left_eq : splitChild? row11391Orientation.signs box11391_2_gram0_run0 0 0 5 10 (110324860391599) false = box11391_2_gram0_left := by decide +kernel

private def box11391_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram0_run0 0 0 5 10 (110324860391599) true).map Grid.toRows)
private def box11391_2_gram0_right : Option (Grid 12) := box11391_2_gram0_rightRows.map Grid.ofRows
private theorem box11391_2_gram0_right_eq : splitChild? row11391Orientation.signs box11391_2_gram0_run0 0 0 5 10 (110324860391599) true = box11391_2_gram0_right := by decide +kernel

private theorem box11391_2_gram1_run : box11391_2_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram0_left

private def box11391_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram0_left 0 0 5 11 (-109020145279022) false).map Grid.toRows)
private def box11391_2_gram1_left : Option (Grid 12) := box11391_2_gram1_leftRows.map Grid.ofRows
private theorem box11391_2_gram1_left_eq : splitChild? row11391Orientation.signs box11391_2_gram0_left 0 0 5 11 (-109020145279022) false = box11391_2_gram1_left := by decide +kernel

private def box11391_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram0_left 0 0 5 11 (-109020145279022) true).map Grid.toRows)
private def box11391_2_gram1_right : Option (Grid 12) := box11391_2_gram1_rightRows.map Grid.ofRows
private theorem box11391_2_gram1_right_eq : splitChild? row11391Orientation.signs box11391_2_gram0_left 0 0 5 11 (-109020145279022) true = box11391_2_gram1_right := by decide +kernel

private theorem box11391_2_gram2_run : box11391_2_gram1_left.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram1_left :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram1_left

private def box11391_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram1_left 0 0 5 10 (63039195157742) false).map Grid.toRows)
private def box11391_2_gram2_left : Option (Grid 12) := box11391_2_gram2_leftRows.map Grid.ofRows
private theorem box11391_2_gram2_left_eq : splitChild? row11391Orientation.signs box11391_2_gram1_left 0 0 5 10 (63039195157742) false = box11391_2_gram2_left := by decide +kernel

private def box11391_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram1_left 0 0 5 10 (63039195157742) true).map Grid.toRows)
private def box11391_2_gram2_right : Option (Grid 12) := box11391_2_gram2_rightRows.map Grid.ofRows
private theorem box11391_2_gram2_right_eq : splitChild? row11391Orientation.signs box11391_2_gram1_left 0 0 5 10 (63039195157742) true = box11391_2_gram2_right := by decide +kernel

private def box11391_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram2_left.bind (run row11391Orientation.signs 13 0x86a9a384b4a998a695a6b4a686a5a465875365ba53b7b5a6a785))).map Grid.toRows)
private def box11391_2_gram3_run0 : Option (Grid 12) := box11391_2_gram3_run0Rows.map Grid.ofRows
private theorem box11391_2_gram3_run0_eq : (box11391_2_gram2_left.bind (run row11391Orientation.signs 13 0x86a9a384b4a998a695a6b4a686a5a465875365ba53b7b5a6a785)) = box11391_2_gram3_run0 := by decide +kernel

private theorem box11391_2_gram3_run : box11391_2_gram2_left.bind (run row11391Orientation.signs 13 0x86a9a384b4a998a695a6b4a686a5a465875365ba53b7b5a6a785) = box11391_2_gram3_run0 :=
  box11391_2_gram3_run0_eq

private def box11391_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram3_run0 0 0 5 11 (-140227009185865) false).map Grid.toRows)
private def box11391_2_gram3_left : Option (Grid 12) := box11391_2_gram3_leftRows.map Grid.ofRows
private theorem box11391_2_gram3_left_eq : splitChild? row11391Orientation.signs box11391_2_gram3_run0 0 0 5 11 (-140227009185865) false = box11391_2_gram3_left := by decide +kernel

private def box11391_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram3_run0 0 0 5 11 (-140227009185865) true).map Grid.toRows)
private def box11391_2_gram3_right : Option (Grid 12) := box11391_2_gram3_rightRows.map Grid.ofRows
private theorem box11391_2_gram3_right_eq : splitChild? row11391Orientation.signs box11391_2_gram3_run0 0 0 5 11 (-140227009185865) true = box11391_2_gram3_right := by decide +kernel

private def box11391_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram3_left.bind (run row11391Orientation.signs 20 0x51b7b5a7b1a7a7b5a175a7b4a794b194a19471945194915497b2917295baa4b997b574b5b275b465))).map Grid.toRows)
private def box11391_2_gram4_run0 : Option (Grid 12) := box11391_2_gram4_run0Rows.map Grid.ofRows
private theorem box11391_2_gram4_run0_eq : (box11391_2_gram3_left.bind (run row11391Orientation.signs 20 0x51b7b5a7b1a7a7b5a175a7b4a794b194a19471945194915497b2917295baa4b997b574b5b275b465)) = box11391_2_gram4_run0 := by decide +kernel

private theorem box11391_2_gram4_run : box11391_2_gram3_left.bind (run row11391Orientation.signs 20 0x51b7b5a7b1a7a7b5a175a7b4a794b194a19471945194915497b2917295baa4b997b574b5b275b465) = box11391_2_gram4_run0 :=
  box11391_2_gram4_run0_eq

def box11391_2_gram4 : Tree 12 := .close 20 0x51b7b5a7b1a7a7b5a175a7b4a794b194a19471945194915497b2917295baa4b997b574b5b275b465
private theorem box11391_2_gram4_checked : box11391_2_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram4_run (by decide +kernel)

private def box11391_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram3_right.bind (run row11391Orientation.signs 21 0x86ba86b986a998a6b87586b4b864875386a953b798a6b3a5b87586b4875386a953b798a6b8a5b3a5b875))).map Grid.toRows)
private def box11391_2_gram5_run0 : Option (Grid 12) := box11391_2_gram5_run0Rows.map Grid.ofRows
private theorem box11391_2_gram5_run0_eq : (box11391_2_gram3_right.bind (run row11391Orientation.signs 21 0x86ba86b986a998a6b87586b4b864875386a953b798a6b3a5b87586b4875386a953b798a6b8a5b3a5b875)) = box11391_2_gram5_run0 := by decide +kernel

private theorem box11391_2_gram5_run : box11391_2_gram3_right.bind (run row11391Orientation.signs 21 0x86ba86b986a998a6b87586b4b864875386a953b798a6b3a5b87586b4875386a953b798a6b8a5b3a5b875) = box11391_2_gram5_run0 :=
  box11391_2_gram5_run0_eq

def box11391_2_gram5 : Tree 12 := .close 21 0x86ba86b986a998a6b87586b4b864875386a953b798a6b3a5b87586b4875386a953b798a6b8a5b3a5b875
private theorem box11391_2_gram5_checked : box11391_2_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram5_run (by decide +kernel)

def box11391_2_gram3 : Tree 12 := .split 13 0x86a9a384b4a998a695a6b4a686a5a465875365ba53b7b5a6a785 5 11 (-140227009185865) box11391_2_gram4 box11391_2_gram5
private theorem box11391_2_gram3_checked : box11391_2_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram3_run box11391_2_gram3_left_eq box11391_2_gram3_right_eq box11391_2_gram4_checked box11391_2_gram5_checked

private def box11391_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram2_right.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_2_gram6_run0 : Option (Grid 12) := box11391_2_gram6_run0Rows.map Grid.ofRows
private theorem box11391_2_gram6_run0_eq : (box11391_2_gram2_right.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_2_gram6_run0 := by decide +kernel

private theorem box11391_2_gram6_run : box11391_2_gram2_right.bind (run row11391Orientation.signs 1 0x65ba) = box11391_2_gram6_run0 :=
  box11391_2_gram6_run0_eq

private def box11391_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram6_run0 0 0 5 11 (-153872410003114) false).map Grid.toRows)
private def box11391_2_gram6_left : Option (Grid 12) := box11391_2_gram6_leftRows.map Grid.ofRows
private theorem box11391_2_gram6_left_eq : splitChild? row11391Orientation.signs box11391_2_gram6_run0 0 0 5 11 (-153872410003114) false = box11391_2_gram6_left := by decide +kernel

private def box11391_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram6_run0 0 0 5 11 (-153872410003114) true).map Grid.toRows)
private def box11391_2_gram6_right : Option (Grid 12) := box11391_2_gram6_rightRows.map Grid.ofRows
private theorem box11391_2_gram6_right_eq : splitChild? row11391Orientation.signs box11391_2_gram6_run0 0 0 5 11 (-153872410003114) true = box11391_2_gram6_right := by decide +kernel

private def box11391_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram6_left.bind (run row11391Orientation.signs 12 0x52b7b5a7b2a7a297a796a785a7b976b9875397b253b7b275))).map Grid.toRows)
private def box11391_2_gram7_run0 : Option (Grid 12) := box11391_2_gram7_run0Rows.map Grid.ofRows
private theorem box11391_2_gram7_run0_eq : (box11391_2_gram6_left.bind (run row11391Orientation.signs 12 0x52b7b5a7b2a7a297a796a785a7b976b9875397b253b7b275)) = box11391_2_gram7_run0 := by decide +kernel

private theorem box11391_2_gram7_run : box11391_2_gram6_left.bind (run row11391Orientation.signs 12 0x52b7b5a7b2a7a297a796a785a7b976b9875397b253b7b275) = box11391_2_gram7_run0 :=
  box11391_2_gram7_run0_eq

def box11391_2_gram7 : Tree 12 := .close 12 0x52b7b5a7b2a7a297a796a785a7b976b9875397b253b7b275
private theorem box11391_2_gram7_checked : box11391_2_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram7_run (by decide +kernel)

private def box11391_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram6_right.bind (run row11391Orientation.signs 7 0xa7b976b997b5b875875395ba53b7))).map Grid.toRows)
private def box11391_2_gram8_run0 : Option (Grid 12) := box11391_2_gram8_run0Rows.map Grid.ofRows
private theorem box11391_2_gram8_run0_eq : (box11391_2_gram6_right.bind (run row11391Orientation.signs 7 0xa7b976b997b5b875875395ba53b7)) = box11391_2_gram8_run0 := by decide +kernel

private theorem box11391_2_gram8_run : box11391_2_gram6_right.bind (run row11391Orientation.signs 7 0xa7b976b997b5b875875395ba53b7) = box11391_2_gram8_run0 :=
  box11391_2_gram8_run0_eq

private def box11391_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram8_run0 0 0 5 10 (86682027774670) false).map Grid.toRows)
private def box11391_2_gram8_left : Option (Grid 12) := box11391_2_gram8_leftRows.map Grid.ofRows
private theorem box11391_2_gram8_left_eq : splitChild? row11391Orientation.signs box11391_2_gram8_run0 0 0 5 10 (86682027774670) false = box11391_2_gram8_left := by decide +kernel

private def box11391_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram8_run0 0 0 5 10 (86682027774670) true).map Grid.toRows)
private def box11391_2_gram8_right : Option (Grid 12) := box11391_2_gram8_rightRows.map Grid.ofRows
private theorem box11391_2_gram8_right_eq : splitChild? row11391Orientation.signs box11391_2_gram8_run0 0 0 5 10 (86682027774670) true = box11391_2_gram8_right := by decide +kernel

private def box11391_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785))).map Grid.toRows)
private def box11391_2_gram9_run0 : Option (Grid 12) := box11391_2_gram9_run0Rows.map Grid.ofRows
private theorem box11391_2_gram9_run0_eq : (box11391_2_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785)) = box11391_2_gram9_run0 := by decide +kernel

private theorem box11391_2_gram9_run : box11391_2_gram8_left.bind (run row11391Orientation.signs 6 0x97b697a697ba76baa7b5a785) = box11391_2_gram9_run0 :=
  box11391_2_gram9_run0_eq

def box11391_2_gram9 : Tree 12 := .close 6 0x97b697a697ba76baa7b5a785
private theorem box11391_2_gram9_checked : box11391_2_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram9_run (by decide +kernel)

private def box11391_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_2_gram10_run0 : Option (Grid 12) := box11391_2_gram10_run0Rows.map Grid.ofRows
private theorem box11391_2_gram10_run0_eq : (box11391_2_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_2_gram10_run0 := by decide +kernel

private theorem box11391_2_gram10_run : box11391_2_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_2_gram10_run0 :=
  box11391_2_gram10_run0_eq

def box11391_2_gram10 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_2_gram10_checked : box11391_2_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram10_run (by decide +kernel)

def box11391_2_gram8 : Tree 12 := .split 7 0xa7b976b997b5b875875395ba53b7 5 10 (86682027774670) box11391_2_gram9 box11391_2_gram10
private theorem box11391_2_gram8_checked : box11391_2_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram8_run box11391_2_gram8_left_eq box11391_2_gram8_right_eq box11391_2_gram9_checked box11391_2_gram10_checked

def box11391_2_gram6 : Tree 12 := .split 1 0x65ba 5 11 (-153872410003114) box11391_2_gram7 box11391_2_gram8
private theorem box11391_2_gram6_checked : box11391_2_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram6_run box11391_2_gram6_left_eq box11391_2_gram6_right_eq box11391_2_gram7_checked box11391_2_gram8_checked

def box11391_2_gram2 : Tree 12 := .split 0 0x0 5 10 (63039195157742) box11391_2_gram3 box11391_2_gram6
private theorem box11391_2_gram2_checked : box11391_2_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram2_run box11391_2_gram2_left_eq box11391_2_gram2_right_eq box11391_2_gram3_checked box11391_2_gram6_checked

private theorem box11391_2_gram11_run : box11391_2_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram1_right

private def box11391_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram1_right 0 0 5 10 (63039195157742) false).map Grid.toRows)
private def box11391_2_gram11_left : Option (Grid 12) := box11391_2_gram11_leftRows.map Grid.ofRows
private theorem box11391_2_gram11_left_eq : splitChild? row11391Orientation.signs box11391_2_gram1_right 0 0 5 10 (63039195157742) false = box11391_2_gram11_left := by decide +kernel

private def box11391_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram1_right 0 0 5 10 (63039195157742) true).map Grid.toRows)
private def box11391_2_gram11_right : Option (Grid 12) := box11391_2_gram11_rightRows.map Grid.ofRows
private theorem box11391_2_gram11_right_eq : splitChild? row11391Orientation.signs box11391_2_gram1_right 0 0 5 10 (63039195157742) true = box11391_2_gram11_right := by decide +kernel

private def box11391_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram11_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_2_gram12_run0 : Option (Grid 12) := box11391_2_gram12_run0Rows.map Grid.ofRows
private theorem box11391_2_gram12_run0_eq : (box11391_2_gram11_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_2_gram12_run0 := by decide +kernel

private theorem box11391_2_gram12_run : box11391_2_gram11_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_2_gram12_run0 :=
  box11391_2_gram12_run0_eq

private def box11391_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram12_run0 0 0 5 11 (-62386837601454) false).map Grid.toRows)
private def box11391_2_gram12_left : Option (Grid 12) := box11391_2_gram12_leftRows.map Grid.ofRows
private theorem box11391_2_gram12_left_eq : splitChild? row11391Orientation.signs box11391_2_gram12_run0 0 0 5 11 (-62386837601454) false = box11391_2_gram12_left := by decide +kernel

private def box11391_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram12_run0 0 0 5 11 (-62386837601454) true).map Grid.toRows)
private def box11391_2_gram12_right : Option (Grid 12) := box11391_2_gram12_rightRows.map Grid.ofRows
private theorem box11391_2_gram12_right_eq : splitChild? row11391Orientation.signs box11391_2_gram12_run0 0 0 5 11 (-62386837601454) true = box11391_2_gram12_right := by decide +kernel

private def box11391_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba))).map Grid.toRows)
private def box11391_2_gram13_run0 : Option (Grid 12) := box11391_2_gram13_run0Rows.map Grid.ofRows
private theorem box11391_2_gram13_run0_eq : (box11391_2_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba)) = box11391_2_gram13_run0 := by decide +kernel

private theorem box11391_2_gram13_run : box11391_2_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba) = box11391_2_gram13_run0 :=
  box11391_2_gram13_run0_eq

private def box11391_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram13_run0 0 0 5 10 (39396362540814) false).map Grid.toRows)
private def box11391_2_gram13_left : Option (Grid 12) := box11391_2_gram13_leftRows.map Grid.ofRows
private theorem box11391_2_gram13_left_eq : splitChild? row11391Orientation.signs box11391_2_gram13_run0 0 0 5 10 (39396362540814) false = box11391_2_gram13_left := by decide +kernel

private def box11391_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram13_run0 0 0 5 10 (39396362540814) true).map Grid.toRows)
private def box11391_2_gram13_right : Option (Grid 12) := box11391_2_gram13_rightRows.map Grid.ofRows
private theorem box11391_2_gram13_right_eq : splitChild? row11391Orientation.signs box11391_2_gram13_run0 0 0 5 10 (39396362540814) true = box11391_2_gram13_right := by decide +kernel

private def box11391_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_2_gram14_run0 : Option (Grid 12) := box11391_2_gram14_run0Rows.map Grid.ofRows
private theorem box11391_2_gram14_run0_eq : (box11391_2_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5)) = box11391_2_gram14_run0 := by decide +kernel

private theorem box11391_2_gram14_run : box11391_2_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5) = box11391_2_gram14_run0 :=
  box11391_2_gram14_run0_eq

def box11391_2_gram14 : Tree 12 := .close 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5
private theorem box11391_2_gram14_checked : box11391_2_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram14_run (by decide +kernel)

private def box11391_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram13_right.bind (run row11391Orientation.signs 20 0xb87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11391_2_gram15_run0 : Option (Grid 12) := box11391_2_gram15_run0Rows.map Grid.ofRows
private theorem box11391_2_gram15_run0_eq : (box11391_2_gram13_right.bind (run row11391Orientation.signs 20 0xb87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba)) = box11391_2_gram15_run0 := by decide +kernel

private theorem box11391_2_gram15_run : box11391_2_gram13_right.bind (run row11391Orientation.signs 20 0xb87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba) = box11391_2_gram15_run0 :=
  box11391_2_gram15_run0_eq

def box11391_2_gram15 : Tree 12 := .close 20 0xb87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba
private theorem box11391_2_gram15_checked : box11391_2_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram15_run (by decide +kernel)

def box11391_2_gram13 : Tree 12 := .split 6 0x86a998a686a998a686a565ba 5 10 (39396362540814) box11391_2_gram14 box11391_2_gram15
private theorem box11391_2_gram13_checked : box11391_2_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram13_run box11391_2_gram13_left_eq box11391_2_gram13_right_eq box11391_2_gram14_checked box11391_2_gram15_checked

private def box11391_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram12_right.bind (run row11391Orientation.signs 17 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5))).map Grid.toRows)
private def box11391_2_gram16_run0 : Option (Grid 12) := box11391_2_gram16_run0Rows.map Grid.ofRows
private theorem box11391_2_gram16_run0_eq : (box11391_2_gram12_right.bind (run row11391Orientation.signs 17 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5)) = box11391_2_gram16_run0 := by decide +kernel

private theorem box11391_2_gram16_run : box11391_2_gram12_right.bind (run row11391Orientation.signs 17 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5) = box11391_2_gram16_run0 :=
  box11391_2_gram16_run0_eq

def box11391_2_gram16 : Tree 12 := .close 17 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5
private theorem box11391_2_gram16_checked : box11391_2_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram16_run (by decide +kernel)

def box11391_2_gram12 : Tree 12 := .split 1 0x95ba 5 11 (-62386837601454) box11391_2_gram13 box11391_2_gram16
private theorem box11391_2_gram12_checked : box11391_2_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram12_run box11391_2_gram12_left_eq box11391_2_gram12_right_eq box11391_2_gram13_checked box11391_2_gram16_checked

private theorem box11391_2_gram17_run : box11391_2_gram11_right.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram11_right :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram11_right

private def box11391_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram11_right 0 0 5 11 (-62386837601454) false).map Grid.toRows)
private def box11391_2_gram17_left : Option (Grid 12) := box11391_2_gram17_leftRows.map Grid.ofRows
private theorem box11391_2_gram17_left_eq : splitChild? row11391Orientation.signs box11391_2_gram11_right 0 0 5 11 (-62386837601454) false = box11391_2_gram17_left := by decide +kernel

private def box11391_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram11_right 0 0 5 11 (-62386837601454) true).map Grid.toRows)
private def box11391_2_gram17_right : Option (Grid 12) := box11391_2_gram17_rightRows.map Grid.ofRows
private theorem box11391_2_gram17_right_eq : splitChild? row11391Orientation.signs box11391_2_gram11_right 0 0 5 11 (-62386837601454) true = box11391_2_gram17_right := by decide +kernel

private theorem box11391_2_gram18_run : box11391_2_gram17_left.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram17_left :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram17_left

private def box11391_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram17_left 0 0 5 10 (86682027774670) false).map Grid.toRows)
private def box11391_2_gram18_left : Option (Grid 12) := box11391_2_gram18_leftRows.map Grid.ofRows
private theorem box11391_2_gram18_left_eq : splitChild? row11391Orientation.signs box11391_2_gram17_left 0 0 5 10 (86682027774670) false = box11391_2_gram18_left := by decide +kernel

private def box11391_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram17_left 0 0 5 10 (86682027774670) true).map Grid.toRows)
private def box11391_2_gram18_right : Option (Grid 12) := box11391_2_gram18_rightRows.map Grid.ofRows
private theorem box11391_2_gram18_right_eq : splitChild? row11391Orientation.signs box11391_2_gram17_left 0 0 5 10 (86682027774670) true = box11391_2_gram18_right := by decide +kernel

private def box11391_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a595ba65ba))).map Grid.toRows)
private def box11391_2_gram19_run0 : Option (Grid 12) := box11391_2_gram19_run0Rows.map Grid.ofRows
private theorem box11391_2_gram19_run0_eq : (box11391_2_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a595ba65ba)) = box11391_2_gram19_run0 := by decide +kernel

private theorem box11391_2_gram19_run : box11391_2_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a595ba65ba) = box11391_2_gram19_run0 :=
  box11391_2_gram19_run0_eq

def box11391_2_gram19 : Tree 12 := .close 11 0xb5a8b896b8758792b8a998a697b586a582a595ba65ba
private theorem box11391_2_gram19_checked : box11391_2_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram19_run (by decide +kernel)

private def box11391_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram18_right.bind (run row11391Orientation.signs 19 0xa976a76276b9a29797b676b297ba76baa7b5a785879298a6b2a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_2_gram20_run0 : Option (Grid 12) := box11391_2_gram20_run0Rows.map Grid.ofRows
private theorem box11391_2_gram20_run0_eq : (box11391_2_gram18_right.bind (run row11391Orientation.signs 19 0xa976a76276b9a29797b676b297ba76baa7b5a785879298a6b2a697b586a582a5a26595ba65ba)) = box11391_2_gram20_run0 := by decide +kernel

private theorem box11391_2_gram20_run : box11391_2_gram18_right.bind (run row11391Orientation.signs 19 0xa976a76276b9a29797b676b297ba76baa7b5a785879298a6b2a697b586a582a5a26595ba65ba) = box11391_2_gram20_run0 :=
  box11391_2_gram20_run0_eq

def box11391_2_gram20 : Tree 12 := .close 19 0xa976a76276b9a29797b676b297ba76baa7b5a785879298a6b2a697b586a582a5a26595ba65ba
private theorem box11391_2_gram20_checked : box11391_2_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram20_run (by decide +kernel)

def box11391_2_gram18 : Tree 12 := .split 0 0x0 5 10 (86682027774670) box11391_2_gram19 box11391_2_gram20
private theorem box11391_2_gram18_checked : box11391_2_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram18_run box11391_2_gram18_left_eq box11391_2_gram18_right_eq box11391_2_gram19_checked box11391_2_gram20_checked

private def box11391_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram17_right.bind (run row11391Orientation.signs 29 0x52baa5b8b5a8b875b8a2b5a28792b8a997b6a2b6b2a598a29852a2b692b6b276b2a582a576b997b6a2b6b2a576b9a2b697b5b2a5a26595ba65ba))).map Grid.toRows)
private def box11391_2_gram21_run0 : Option (Grid 12) := box11391_2_gram21_run0Rows.map Grid.ofRows
private theorem box11391_2_gram21_run0_eq : (box11391_2_gram17_right.bind (run row11391Orientation.signs 29 0x52baa5b8b5a8b875b8a2b5a28792b8a997b6a2b6b2a598a29852a2b692b6b276b2a582a576b997b6a2b6b2a576b9a2b697b5b2a5a26595ba65ba)) = box11391_2_gram21_run0 := by decide +kernel

private theorem box11391_2_gram21_run : box11391_2_gram17_right.bind (run row11391Orientation.signs 29 0x52baa5b8b5a8b875b8a2b5a28792b8a997b6a2b6b2a598a29852a2b692b6b276b2a582a576b997b6a2b6b2a576b9a2b697b5b2a5a26595ba65ba) = box11391_2_gram21_run0 :=
  box11391_2_gram21_run0_eq

def box11391_2_gram21 : Tree 12 := .close 29 0x52baa5b8b5a8b875b8a2b5a28792b8a997b6a2b6b2a598a29852a2b692b6b276b2a582a576b997b6a2b6b2a576b9a2b697b5b2a5a26595ba65ba
private theorem box11391_2_gram21_checked : box11391_2_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram21_run (by decide +kernel)

def box11391_2_gram17 : Tree 12 := .split 0 0x0 5 11 (-62386837601454) box11391_2_gram18 box11391_2_gram21
private theorem box11391_2_gram17_checked : box11391_2_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram17_run box11391_2_gram17_left_eq box11391_2_gram17_right_eq box11391_2_gram18_checked box11391_2_gram21_checked

def box11391_2_gram11 : Tree 12 := .split 0 0x0 5 10 (63039195157742) box11391_2_gram12 box11391_2_gram17
private theorem box11391_2_gram11_checked : box11391_2_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram11_run box11391_2_gram11_left_eq box11391_2_gram11_right_eq box11391_2_gram12_checked box11391_2_gram17_checked

def box11391_2_gram1 : Tree 12 := .split 0 0x0 5 11 (-109020145279022) box11391_2_gram2 box11391_2_gram11
private theorem box11391_2_gram1_checked : box11391_2_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram1_run box11391_2_gram1_left_eq box11391_2_gram1_right_eq box11391_2_gram2_checked box11391_2_gram11_checked

private def box11391_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8))).map Grid.toRows)
private def box11391_2_gram22_run0 : Option (Grid 12) := box11391_2_gram22_run0Rows.map Grid.ofRows
private theorem box11391_2_gram22_run0_eq : (box11391_2_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8)) = box11391_2_gram22_run0 := by decide +kernel

private theorem box11391_2_gram22_run : box11391_2_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8) = box11391_2_gram22_run0 :=
  box11391_2_gram22_run0_eq

private def box11391_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram22_run0 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box11391_2_gram22_left : Option (Grid 12) := box11391_2_gram22_leftRows.map Grid.ofRows
private theorem box11391_2_gram22_left_eq : splitChild? row11391Orientation.signs box11391_2_gram22_run0 0 0 5 11 (-110324860391599) false = box11391_2_gram22_left := by decide +kernel

private def box11391_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram22_run0 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box11391_2_gram22_right : Option (Grid 12) := box11391_2_gram22_rightRows.map Grid.ofRows
private theorem box11391_2_gram22_right_eq : splitChild? row11391Orientation.signs box11391_2_gram22_run0 0 0 5 11 (-110324860391599) true = box11391_2_gram22_right := by decide +kernel

private theorem box11391_2_gram23_run : box11391_2_gram22_left.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram22_left :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram22_left

private def box11391_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram22_left 0 0 5 10 (157610525625455) false).map Grid.toRows)
private def box11391_2_gram23_left : Option (Grid 12) := box11391_2_gram23_leftRows.map Grid.ofRows
private theorem box11391_2_gram23_left_eq : splitChild? row11391Orientation.signs box11391_2_gram22_left 0 0 5 10 (157610525625455) false = box11391_2_gram23_left := by decide +kernel

private def box11391_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram22_left 0 0 5 10 (157610525625455) true).map Grid.toRows)
private def box11391_2_gram23_right : Option (Grid 12) := box11391_2_gram23_rightRows.map Grid.ofRows
private theorem box11391_2_gram23_right_eq : splitChild? row11391Orientation.signs box11391_2_gram22_left 0 0 5 10 (157610525625455) true = box11391_2_gram23_right := by decide +kernel

private def box11391_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram23_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5))).map Grid.toRows)
private def box11391_2_gram24_run0 : Option (Grid 12) := box11391_2_gram24_run0Rows.map Grid.ofRows
private theorem box11391_2_gram24_run0_eq : (box11391_2_gram23_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5)) = box11391_2_gram24_run0 := by decide +kernel

private theorem box11391_2_gram24_run : box11391_2_gram23_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5) = box11391_2_gram24_run0 :=
  box11391_2_gram24_run0_eq

private def box11391_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram24_run0 0 0 5 11 (-157610525625456) false).map Grid.toRows)
private def box11391_2_gram24_left : Option (Grid 12) := box11391_2_gram24_leftRows.map Grid.ofRows
private theorem box11391_2_gram24_left_eq : splitChild? row11391Orientation.signs box11391_2_gram24_run0 0 0 5 11 (-157610525625456) false = box11391_2_gram24_left := by decide +kernel

private def box11391_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram24_run0 0 0 5 11 (-157610525625456) true).map Grid.toRows)
private def box11391_2_gram24_right : Option (Grid 12) := box11391_2_gram24_rightRows.map Grid.ofRows
private theorem box11391_2_gram24_right_eq : splitChild? row11391Orientation.signs box11391_2_gram24_run0 0 0 5 11 (-157610525625456) true = box11391_2_gram24_right := by decide +kernel

private def box11391_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram24_left.bind (run row11391Orientation.signs 20 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b8a2b85253b7a2b674b582b5b875b275b465))).map Grid.toRows)
private def box11391_2_gram25_run0 : Option (Grid 12) := box11391_2_gram25_run0Rows.map Grid.ofRows
private theorem box11391_2_gram25_run0_eq : (box11391_2_gram24_left.bind (run row11391Orientation.signs 20 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b8a2b85253b7a2b674b582b5b875b275b465)) = box11391_2_gram25_run0 := by decide +kernel

private theorem box11391_2_gram25_run : box11391_2_gram24_left.bind (run row11391Orientation.signs 20 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b8a2b85253b7a2b674b582b5b875b275b465) = box11391_2_gram25_run0 :=
  box11391_2_gram25_run0_eq

def box11391_2_gram25 : Tree 12 := .close 20 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b8a2b85253b7a2b674b582b5b875b275b465
private theorem box11391_2_gram25_checked : box11391_2_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram25_run (by decide +kernel)

private theorem box11391_2_gram26_run : box11391_2_gram24_right.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram24_right :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram24_right

private def box11391_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram24_right 0 0 5 11 (-133967693008528) false).map Grid.toRows)
private def box11391_2_gram26_left : Option (Grid 12) := box11391_2_gram26_leftRows.map Grid.ofRows
private theorem box11391_2_gram26_left_eq : splitChild? row11391Orientation.signs box11391_2_gram24_right 0 0 5 11 (-133967693008528) false = box11391_2_gram26_left := by decide +kernel

private def box11391_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram24_right 0 0 5 11 (-133967693008528) true).map Grid.toRows)
private def box11391_2_gram26_right : Option (Grid 12) := box11391_2_gram26_rightRows.map Grid.ofRows
private theorem box11391_2_gram26_right_eq : splitChild? row11391Orientation.signs box11391_2_gram24_right 0 0 5 11 (-133967693008528) true = box11391_2_gram26_right := by decide +kernel

private def box11391_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram26_left.bind (run row11391Orientation.signs 13 0xb2a9a2b8b2a8a297a7b597b582b5b8a5a785b875875395ba53b7))).map Grid.toRows)
private def box11391_2_gram27_run0 : Option (Grid 12) := box11391_2_gram27_run0Rows.map Grid.ofRows
private theorem box11391_2_gram27_run0_eq : (box11391_2_gram26_left.bind (run row11391Orientation.signs 13 0xb2a9a2b8b2a8a297a7b597b582b5b8a5a785b875875395ba53b7)) = box11391_2_gram27_run0 := by decide +kernel

private theorem box11391_2_gram27_run : box11391_2_gram26_left.bind (run row11391Orientation.signs 13 0xb2a9a2b8b2a8a297a7b597b582b5b8a5a785b875875395ba53b7) = box11391_2_gram27_run0 :=
  box11391_2_gram27_run0_eq

def box11391_2_gram27 : Tree 12 := .close 13 0xb2a9a2b8b2a8a297a7b597b582b5b8a5a785b875875395ba53b7
private theorem box11391_2_gram27_checked : box11391_2_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram27_run (by decide +kernel)

private def box11391_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram26_right.bind (run row11391Orientation.signs 7 0x98b698a686a598ba86bab8a5b875))).map Grid.toRows)
private def box11391_2_gram28_run0 : Option (Grid 12) := box11391_2_gram28_run0Rows.map Grid.ofRows
private theorem box11391_2_gram28_run0_eq : (box11391_2_gram26_right.bind (run row11391Orientation.signs 7 0x98b698a686a598ba86bab8a5b875)) = box11391_2_gram28_run0 := by decide +kernel

private theorem box11391_2_gram28_run : box11391_2_gram26_right.bind (run row11391Orientation.signs 7 0x98b698a686a598ba86bab8a5b875) = box11391_2_gram28_run0 :=
  box11391_2_gram28_run0_eq

def box11391_2_gram28 : Tree 12 := .close 7 0x98b698a686a598ba86bab8a5b875
private theorem box11391_2_gram28_checked : box11391_2_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram28_run (by decide +kernel)

def box11391_2_gram26 : Tree 12 := .split 0 0x0 5 11 (-133967693008528) box11391_2_gram27 box11391_2_gram28
private theorem box11391_2_gram26_checked : box11391_2_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram26_run box11391_2_gram26_left_eq box11391_2_gram26_right_eq box11391_2_gram27_checked box11391_2_gram28_checked

def box11391_2_gram24 : Tree 12 := .split 5 0xa785875365ba53a882a5 5 11 (-157610525625456) box11391_2_gram25 box11391_2_gram26
private theorem box11391_2_gram24_checked : box11391_2_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram24_run box11391_2_gram24_left_eq box11391_2_gram24_right_eq box11391_2_gram25_checked box11391_2_gram26_checked

private def box11391_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram23_right.bind (run row11391Orientation.signs 29 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a4a4b9b4a8b89674a5a785b87598a486a48753b8524031b4a953a8b2a682a5a485a285))).map Grid.toRows)
private def box11391_2_gram29_run0 : Option (Grid 12) := box11391_2_gram29_run0Rows.map Grid.ofRows
private theorem box11391_2_gram29_run0_eq : (box11391_2_gram23_right.bind (run row11391Orientation.signs 29 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a4a4b9b4a8b89674a5a785b87598a486a48753b8524031b4a953a8b2a682a5a485a285)) = box11391_2_gram29_run0 := by decide +kernel

private theorem box11391_2_gram29_run : box11391_2_gram23_right.bind (run row11391Orientation.signs 29 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a4a4b9b4a8b89674a5a785b87598a486a48753b8524031b4a953a8b2a682a5a485a285) = box11391_2_gram29_run0 :=
  box11391_2_gram29_run0_eq

def box11391_2_gram29 : Tree 12 := .close 29 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a4a4b9b4a8b89674a5a785b87598a486a48753b8524031b4a953a8b2a682a5a485a285
private theorem box11391_2_gram29_checked : box11391_2_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram29_run (by decide +kernel)

def box11391_2_gram23 : Tree 12 := .split 0 0x0 5 10 (157610525625455) box11391_2_gram24 box11391_2_gram29
private theorem box11391_2_gram23_checked : box11391_2_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram23_run box11391_2_gram23_left_eq box11391_2_gram23_right_eq box11391_2_gram24_checked box11391_2_gram29_checked

private def box11391_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram22_right.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_2_gram30_run0 : Option (Grid 12) := box11391_2_gram30_run0Rows.map Grid.ofRows
private theorem box11391_2_gram30_run0_eq : (box11391_2_gram22_right.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_2_gram30_run0 := by decide +kernel

private theorem box11391_2_gram30_run : box11391_2_gram22_right.bind (run row11391Orientation.signs 1 0x95ba) = box11391_2_gram30_run0 :=
  box11391_2_gram30_run0_eq

private def box11391_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram30_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11391_2_gram30_left : Option (Grid 12) := box11391_2_gram30_leftRows.map Grid.ofRows
private theorem box11391_2_gram30_left_eq : splitChild? row11391Orientation.signs box11391_2_gram30_run0 0 0 5 11 (-63039195157743) false = box11391_2_gram30_left := by decide +kernel

private def box11391_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram30_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11391_2_gram30_right : Option (Grid 12) := box11391_2_gram30_rightRows.map Grid.ofRows
private theorem box11391_2_gram30_right_eq : splitChild? row11391Orientation.signs box11391_2_gram30_run0 0 0 5 11 (-63039195157743) true = box11391_2_gram30_right := by decide +kernel

private theorem box11391_2_gram31_run : box11391_2_gram30_left.bind (run row11391Orientation.signs 0 0x0) = box11391_2_gram30_left :=
  run_from_zero row11391Orientation.signs 0 box11391_2_gram30_left

private def box11391_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram30_left 0 0 5 10 (154524767559402) false).map Grid.toRows)
private def box11391_2_gram31_left : Option (Grid 12) := box11391_2_gram31_leftRows.map Grid.ofRows
private theorem box11391_2_gram31_left_eq : splitChild? row11391Orientation.signs box11391_2_gram30_left 0 0 5 10 (154524767559402) false = box11391_2_gram31_left := by decide +kernel

private def box11391_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram30_left 0 0 5 10 (154524767559402) true).map Grid.toRows)
private def box11391_2_gram31_right : Option (Grid 12) := box11391_2_gram31_rightRows.map Grid.ofRows
private theorem box11391_2_gram31_right_eq : splitChild? row11391Orientation.signs box11391_2_gram30_left 0 0 5 10 (154524767559402) true = box11391_2_gram31_right := by decide +kernel

private def box11391_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram31_left.bind (run row11391Orientation.signs 4 0x86a595ba65ba82a5))).map Grid.toRows)
private def box11391_2_gram32_run0 : Option (Grid 12) := box11391_2_gram32_run0Rows.map Grid.ofRows
private theorem box11391_2_gram32_run0_eq : (box11391_2_gram31_left.bind (run row11391Orientation.signs 4 0x86a595ba65ba82a5)) = box11391_2_gram32_run0 := by decide +kernel

private theorem box11391_2_gram32_run : box11391_2_gram31_left.bind (run row11391Orientation.signs 4 0x86a595ba65ba82a5) = box11391_2_gram32_run0 :=
  box11391_2_gram32_run0_eq

private def box11391_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram32_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box11391_2_gram32_left : Option (Grid 12) := box11391_2_gram32_leftRows.map Grid.ofRows
private theorem box11391_2_gram32_left_eq : splitChild? row11391Orientation.signs box11391_2_gram32_run0 0 0 5 11 (-86682027774671) false = box11391_2_gram32_left := by decide +kernel

private def box11391_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_2_gram32_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box11391_2_gram32_right : Option (Grid 12) := box11391_2_gram32_rightRows.map Grid.ofRows
private theorem box11391_2_gram32_right_eq : splitChild? row11391Orientation.signs box11391_2_gram32_run0 0 0 5 11 (-86682027774671) true = box11391_2_gram32_right := by decide +kernel

private def box11391_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram32_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_2_gram33_run0 : Option (Grid 12) := box11391_2_gram33_run0Rows.map Grid.ofRows
private theorem box11391_2_gram33_run0_eq : (box11391_2_gram32_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875)) = box11391_2_gram33_run0 := by decide +kernel

private theorem box11391_2_gram33_run : box11391_2_gram32_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875) = box11391_2_gram33_run0 :=
  box11391_2_gram33_run0_eq

def box11391_2_gram33 : Tree 12 := .close 7 0x86ba86b9b8a998a686b5b8a5b875
private theorem box11391_2_gram33_checked : box11391_2_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box11391_2_gram33_run (by decide +kernel)

private def box11391_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram32_right.bind (run row11391Orientation.signs 15 0xa285a265658286ba65ba82ba82b9b8a998a6b27686b576b5b8a5b295b875))).map Grid.toRows)
private def box11391_2_gram34_run0 : Option (Grid 12) := box11391_2_gram34_run0Rows.map Grid.ofRows
private theorem box11391_2_gram34_run0_eq : (box11391_2_gram32_right.bind (run row11391Orientation.signs 15 0xa285a265658286ba65ba82ba82b9b8a998a6b27686b576b5b8a5b295b875)) = box11391_2_gram34_run0 := by decide +kernel

private theorem box11391_2_gram34_run : box11391_2_gram32_right.bind (run row11391Orientation.signs 15 0xa285a265658286ba65ba82ba82b9b8a998a6b27686b576b5b8a5b295b875) = box11391_2_gram34_run0 :=
  box11391_2_gram34_run0_eq

def box11391_2_gram34 : Tree 12 := .close 15 0xa285a265658286ba65ba82ba82b9b8a998a6b27686b576b5b8a5b295b875
private theorem box11391_2_gram34_checked : box11391_2_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram34_run (by decide +kernel)

def box11391_2_gram32 : Tree 12 := .split 4 0x86a595ba65ba82a5 5 11 (-86682027774671) box11391_2_gram33 box11391_2_gram34
private theorem box11391_2_gram32_checked : box11391_2_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram32_run box11391_2_gram32_left_eq box11391_2_gram32_right_eq box11391_2_gram33_checked box11391_2_gram34_checked

private def box11391_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram31_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485))).map Grid.toRows)
private def box11391_2_gram35_run0 : Option (Grid 12) := box11391_2_gram35_run0Rows.map Grid.ofRows
private theorem box11391_2_gram35_run0_eq : (box11391_2_gram31_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485)) = box11391_2_gram35_run0 := by decide +kernel

private theorem box11391_2_gram35_run : box11391_2_gram31_right.bind (run row11391Orientation.signs 9 0x84a9a4b898b6b8a6b87586a4875353a8a485) = box11391_2_gram35_run0 :=
  box11391_2_gram35_run0_eq

def box11391_2_gram35 : Tree 12 := .close 9 0x84a9a4b898b6b8a6b87586a4875353a8a485
private theorem box11391_2_gram35_checked : box11391_2_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram35_run (by decide +kernel)

def box11391_2_gram31 : Tree 12 := .split 0 0x0 5 10 (154524767559402) box11391_2_gram32 box11391_2_gram35
private theorem box11391_2_gram31_checked : box11391_2_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box11391_2_gram31_run box11391_2_gram31_left_eq box11391_2_gram31_right_eq box11391_2_gram32_checked box11391_2_gram35_checked

private def box11391_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram30_right.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271872176b997b6a2b692b6b27682a5b29597a2985276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5))).map Grid.toRows)
private def box11391_2_gram36_run0 : Option (Grid 12) := box11391_2_gram36_run0Rows.map Grid.ofRows
private theorem box11391_2_gram36_run0_eq : (box11391_2_gram30_right.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271872176b997b6a2b692b6b27682a5b29597a2985276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5)) = box11391_2_gram36_run0 := by decide +kernel

private def box11391_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram36_run0.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271))).map Grid.toRows)
private def box11391_2_gram36_run32 : Option (Grid 12) := box11391_2_gram36_run32Rows.map Grid.ofRows
private theorem box11391_2_gram36_run32_eq : (box11391_2_gram36_run0.bind (run row11391Orientation.signs 32 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271)) = box11391_2_gram36_run32 := by decide +kernel

private def box11391_2_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_2_gram36_run32.bind (run row11391Orientation.signs 8 0xb2a6a285829398a29372827187212130))).map Grid.toRows)
private def box11391_2_gram36_run64 : Option (Grid 12) := box11391_2_gram36_run64Rows.map Grid.ofRows
private theorem box11391_2_gram36_run64_eq : (box11391_2_gram36_run32.bind (run row11391Orientation.signs 8 0xb2a6a285829398a29372827187212130)) = box11391_2_gram36_run64 := by decide +kernel

private theorem box11391_2_gram36_run : box11391_2_gram30_right.bind (run row11391Orientation.signs 72 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271872176b997b6a2b692b6b27682a5b29597a2985276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5) = box11391_2_gram36_run64 :=
  run_from_eq row11391Orientation.signs 32 40 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271872176b997b6a2b692b6b27682a5b29597a2985276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5 box11391_2_gram36_run0_eq (run_from_eq row11391Orientation.signs 32 8 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271 box11391_2_gram36_run32_eq (box11391_2_gram36_run64_eq))

def box11391_2_gram36 : Tree 12 := .close 72 0xb2a6a285829398a29372827187212130321097ba72baa7b9b2a721a797b6a2b692b6b27682a5a78597a2a792879282712130321076b9b2a721a797b6a2b692b6b276b295a78598a297a287a2a7928271872176b997b6a2b692b6b27682a5b29597a2985276b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba76b9a5b997b5
private theorem box11391_2_gram36_checked : box11391_2_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box11391_2_gram36_run (by decide +kernel)

def box11391_2_gram30 : Tree 12 := .split 1 0x95ba 5 11 (-63039195157743) box11391_2_gram31 box11391_2_gram36
private theorem box11391_2_gram30_checked : box11391_2_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram30_run box11391_2_gram30_left_eq box11391_2_gram30_right_eq box11391_2_gram31_checked box11391_2_gram36_checked

def box11391_2_gram22 : Tree 12 := .split 3 0x8271875353a8 5 11 (-110324860391599) box11391_2_gram23 box11391_2_gram30
private theorem box11391_2_gram22_checked : box11391_2_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_2_gram22_run box11391_2_gram22_left_eq box11391_2_gram22_right_eq box11391_2_gram23_checked box11391_2_gram30_checked

def box11391_2_gram0 : Tree 12 := .split 10 0x814343812130a2b6b276a3849384a184b3723270 5 10 (110324860391599) box11391_2_gram1 box11391_2_gram22
private theorem box11391_2_gram0_checked : box11391_2_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_2_start = true :=
  Tree.checkToFrom_split_eq box11391_2_gram0_run box11391_2_gram0_left_eq box11391_2_gram0_right_eq box11391_2_gram1_checked box11391_2_gram22_checked

def box11391_2 : CoherenceTree 12 := .box box11391_2_gram0

theorem box11391_2_checked : box11391_2.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11391_2_gram0)
    box11391_2_start_eq box11391_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
