module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11391_9_start : Option (Grid 12) := box11391_9_startRows.map Grid.ofRows
private theorem box11391_9_start_eq : (some (angleStart row11391Pattern row11391Cuts (207112806300908, 207482242207841))) = box11391_9_start := by decide +kernel

private def box11391_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_start.bind (run row11391Orientation.signs 2 0xa384b372))).map Grid.toRows)
private def box11391_9_gram0_run0 : Option (Grid 12) := box11391_9_gram0_run0Rows.map Grid.ofRows
private theorem box11391_9_gram0_run0_eq : (box11391_9_start.bind (run row11391Orientation.signs 2 0xa384b372)) = box11391_9_gram0_run0 := by decide +kernel

private theorem box11391_9_gram0_run : box11391_9_start.bind (run row11391Orientation.signs 2 0xa384b372) = box11391_9_gram0_run0 :=
  box11391_9_gram0_run0_eq

private def box11391_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram0_run0 0 0 5 10 (115399824534877) false).map Grid.toRows)
private def box11391_9_gram0_left : Option (Grid 12) := box11391_9_gram0_leftRows.map Grid.ofRows
private theorem box11391_9_gram0_left_eq : splitChild? row11391Orientation.signs box11391_9_gram0_run0 0 0 5 10 (115399824534877) false = box11391_9_gram0_left := by decide +kernel

private def box11391_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram0_run0 0 0 5 10 (115399824534877) true).map Grid.toRows)
private def box11391_9_gram0_right : Option (Grid 12) := box11391_9_gram0_rightRows.map Grid.ofRows
private theorem box11391_9_gram0_right_eq : splitChild? row11391Orientation.signs box11391_9_gram0_run0 0 0 5 10 (115399824534877) true = box11391_9_gram0_right := by decide +kernel

private theorem box11391_9_gram1_run : box11391_9_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram0_left

private def box11391_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram0_left 0 0 5 11 (-108730427570369) false).map Grid.toRows)
private def box11391_9_gram1_left : Option (Grid 12) := box11391_9_gram1_leftRows.map Grid.ofRows
private theorem box11391_9_gram1_left_eq : splitChild? row11391Orientation.signs box11391_9_gram0_left 0 0 5 11 (-108730427570369) false = box11391_9_gram1_left := by decide +kernel

private def box11391_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram0_left 0 0 5 11 (-108730427570369) true).map Grid.toRows)
private def box11391_9_gram1_right : Option (Grid 12) := box11391_9_gram1_rightRows.map Grid.ofRows
private theorem box11391_9_gram1_right_eq : splitChild? row11391Orientation.signs box11391_9_gram0_left 0 0 5 11 (-108730427570369) true = box11391_9_gram1_right := by decide +kernel

private def box11391_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7))).map Grid.toRows)
private def box11391_9_gram2_run0 : Option (Grid 12) := box11391_9_gram2_run0Rows.map Grid.ofRows
private theorem box11391_9_gram2_run0_eq : (box11391_9_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7)) = box11391_9_gram2_run0 := by decide +kernel

private theorem box11391_9_gram2_run : box11391_9_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7) = box11391_9_gram2_run0 :=
  box11391_9_gram2_run0_eq

private def box11391_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram2_run0 0 0 5 10 (69358615698395) false).map Grid.toRows)
private def box11391_9_gram2_left : Option (Grid 12) := box11391_9_gram2_leftRows.map Grid.ofRows
private theorem box11391_9_gram2_left_eq : splitChild? row11391Orientation.signs box11391_9_gram2_run0 0 0 5 10 (69358615698395) false = box11391_9_gram2_left := by decide +kernel

private def box11391_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram2_run0 0 0 5 10 (69358615698395) true).map Grid.toRows)
private def box11391_9_gram2_right : Option (Grid 12) := box11391_9_gram2_rightRows.map Grid.ofRows
private theorem box11391_9_gram2_right_eq : splitChild? row11391Orientation.signs box11391_9_gram2_run0 0 0 5 10 (69358615698395) true = box11391_9_gram2_right := by decide +kernel

private def box11391_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6))).map Grid.toRows)
private def box11391_9_gram3_run0 : Option (Grid 12) := box11391_9_gram3_run0Rows.map Grid.ofRows
private theorem box11391_9_gram3_run0_eq : (box11391_9_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6)) = box11391_9_gram3_run0 := by decide +kernel

private theorem box11391_9_gram3_run : box11391_9_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6) = box11391_9_gram3_run0 :=
  box11391_9_gram3_run0_eq

private def box11391_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram3_run0 0 0 5 11 (-136529677511256) false).map Grid.toRows)
private def box11391_9_gram3_left : Option (Grid 12) := box11391_9_gram3_leftRows.map Grid.ofRows
private theorem box11391_9_gram3_left_eq : splitChild? row11391Orientation.signs box11391_9_gram3_run0 0 0 5 11 (-136529677511256) false = box11391_9_gram3_left := by decide +kernel

private def box11391_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram3_run0 0 0 5 11 (-136529677511256) true).map Grid.toRows)
private def box11391_9_gram3_right : Option (Grid 12) := box11391_9_gram3_rightRows.map Grid.ofRows
private theorem box11391_9_gram3_right_eq : splitChild? row11391Orientation.signs box11391_9_gram3_run0 0 0 5 11 (-136529677511256) true = box11391_9_gram3_right := by decide +kernel

private def box11391_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6))).map Grid.toRows)
private def box11391_9_gram4_run0 : Option (Grid 12) := box11391_9_gram4_run0Rows.map Grid.ofRows
private theorem box11391_9_gram4_run0_eq : (box11391_9_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6)) = box11391_9_gram4_run0 := by decide +kernel

private theorem box11391_9_gram4_run : box11391_9_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6) = box11391_9_gram4_run0 :=
  box11391_9_gram4_run0_eq

def box11391_9_gram4 : Tree 12 := .close 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6
private theorem box11391_9_gram4_checked : box11391_9_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram4_run (by decide +kernel)

private def box11391_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram3_right.bind (run row11391Orientation.signs 7 0xb4a998a6b49595ba86a998a6b875))).map Grid.toRows)
private def box11391_9_gram5_run0 : Option (Grid 12) := box11391_9_gram5_run0Rows.map Grid.ofRows
private theorem box11391_9_gram5_run0_eq : (box11391_9_gram3_right.bind (run row11391Orientation.signs 7 0xb4a998a6b49595ba86a998a6b875)) = box11391_9_gram5_run0 := by decide +kernel

private theorem box11391_9_gram5_run : box11391_9_gram3_right.bind (run row11391Orientation.signs 7 0xb4a998a6b49595ba86a998a6b875) = box11391_9_gram5_run0 :=
  box11391_9_gram5_run0_eq

private def box11391_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram5_run0 0 0 5 10 (46338011280154) false).map Grid.toRows)
private def box11391_9_gram5_left : Option (Grid 12) := box11391_9_gram5_leftRows.map Grid.ofRows
private theorem box11391_9_gram5_left_eq : splitChild? row11391Orientation.signs box11391_9_gram5_run0 0 0 5 10 (46338011280154) false = box11391_9_gram5_left := by decide +kernel

private def box11391_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram5_run0 0 0 5 10 (46338011280154) true).map Grid.toRows)
private def box11391_9_gram5_right : Option (Grid 12) := box11391_9_gram5_rightRows.map Grid.ofRows
private theorem box11391_9_gram5_right_eq : splitChild? row11391Orientation.signs box11391_9_gram5_run0 0 0 5 10 (46338011280154) true = box11391_9_gram5_right := by decide +kernel

private def box11391_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram5_left.bind (run row11391Orientation.signs 13 0x86ba86b986a998a6b875b864875386a953b798a6b8a586a5b3a5))).map Grid.toRows)
private def box11391_9_gram6_run0 : Option (Grid 12) := box11391_9_gram6_run0Rows.map Grid.ofRows
private theorem box11391_9_gram6_run0_eq : (box11391_9_gram5_left.bind (run row11391Orientation.signs 13 0x86ba86b986a998a6b875b864875386a953b798a6b8a586a5b3a5)) = box11391_9_gram6_run0 := by decide +kernel

private theorem box11391_9_gram6_run : box11391_9_gram5_left.bind (run row11391Orientation.signs 13 0x86ba86b986a998a6b875b864875386a953b798a6b8a586a5b3a5) = box11391_9_gram6_run0 :=
  box11391_9_gram6_run0_eq

def box11391_9_gram6 : Tree 12 := .close 13 0x86ba86b986a998a6b875b864875386a953b798a6b8a586a5b3a5
private theorem box11391_9_gram6_checked : box11391_9_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram6_run (by decide +kernel)

private def box11391_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5))).map Grid.toRows)
private def box11391_9_gram7_run0 : Option (Grid 12) := box11391_9_gram7_run0Rows.map Grid.ofRows
private theorem box11391_9_gram7_run0_eq : (box11391_9_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5)) = box11391_9_gram7_run0 := by decide +kernel

private theorem box11391_9_gram7_run : box11391_9_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5) = box11391_9_gram7_run0 :=
  box11391_9_gram7_run0_eq

def box11391_9_gram7 : Tree 12 := .close 5 0x84b6b896b486b8a586a5
private theorem box11391_9_gram7_checked : box11391_9_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram7_run (by decide +kernel)

def box11391_9_gram5 : Tree 12 := .split 7 0xb4a998a6b49595ba86a998a6b875 5 10 (46338011280154) box11391_9_gram6 box11391_9_gram7
private theorem box11391_9_gram5_checked : box11391_9_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram5_run box11391_9_gram5_left_eq box11391_9_gram5_right_eq box11391_9_gram6_checked box11391_9_gram7_checked

def box11391_9_gram3 : Tree 12 := .split 4 0x86a5a46565bab5a6 5 11 (-136529677511256) box11391_9_gram4 box11391_9_gram5
private theorem box11391_9_gram3_checked : box11391_9_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram3_run box11391_9_gram3_left_eq box11391_9_gram3_right_eq box11391_9_gram4_checked box11391_9_gram5_checked

private def box11391_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_9_gram8_run0 : Option (Grid 12) := box11391_9_gram8_run0Rows.map Grid.ofRows
private theorem box11391_9_gram8_run0_eq : (box11391_9_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_9_gram8_run0 := by decide +kernel

private theorem box11391_9_gram8_run : box11391_9_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_9_gram8_run0 :=
  box11391_9_gram8_run0_eq

private def box11391_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram8_run0 0 0 5 11 (-149406893382079) false).map Grid.toRows)
private def box11391_9_gram8_left : Option (Grid 12) := box11391_9_gram8_leftRows.map Grid.ofRows
private theorem box11391_9_gram8_left_eq : splitChild? row11391Orientation.signs box11391_9_gram8_run0 0 0 5 11 (-149406893382079) false = box11391_9_gram8_left := by decide +kernel

private def box11391_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram8_run0 0 0 5 11 (-149406893382079) true).map Grid.toRows)
private def box11391_9_gram8_right : Option (Grid 12) := box11391_9_gram8_rightRows.map Grid.ofRows
private theorem box11391_9_gram8_right_eq : splitChild? row11391Orientation.signs box11391_9_gram8_run0 0 0 5 11 (-149406893382079) true = box11391_9_gram8_right := by decide +kernel

private def box11391_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram8_left.bind (run row11391Orientation.signs 15 0x812082baa2b7a796b87576a9a785875397b276b253b797b582b5b875b275))).map Grid.toRows)
private def box11391_9_gram9_run0 : Option (Grid 12) := box11391_9_gram9_run0Rows.map Grid.ofRows
private theorem box11391_9_gram9_run0_eq : (box11391_9_gram8_left.bind (run row11391Orientation.signs 15 0x812082baa2b7a796b87576a9a785875397b276b253b797b582b5b875b275)) = box11391_9_gram9_run0 := by decide +kernel

private theorem box11391_9_gram9_run : box11391_9_gram8_left.bind (run row11391Orientation.signs 15 0x812082baa2b7a796b87576a9a785875397b276b253b797b582b5b875b275) = box11391_9_gram9_run0 :=
  box11391_9_gram9_run0_eq

def box11391_9_gram9 : Tree 12 := .close 15 0x812082baa2b7a796b87576a9a785875397b276b253b797b582b5b875b275
private theorem box11391_9_gram9_checked : box11391_9_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram9_run (by decide +kernel)

private def box11391_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_9_gram10_run0 : Option (Grid 12) := box11391_9_gram10_run0Rows.map Grid.ofRows
private theorem box11391_9_gram10_run0_eq : (box11391_9_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_9_gram10_run0 := by decide +kernel

private theorem box11391_9_gram10_run : box11391_9_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_9_gram10_run0 :=
  box11391_9_gram10_run0_eq

private def box11391_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram10_run0 0 0 5 10 (92379220116636) false).map Grid.toRows)
private def box11391_9_gram10_left : Option (Grid 12) := box11391_9_gram10_leftRows.map Grid.ofRows
private theorem box11391_9_gram10_left_eq : splitChild? row11391Orientation.signs box11391_9_gram10_run0 0 0 5 10 (92379220116636) false = box11391_9_gram10_left := by decide +kernel

private def box11391_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram10_run0 0 0 5 10 (92379220116636) true).map Grid.toRows)
private def box11391_9_gram10_right : Option (Grid 12) := box11391_9_gram10_rightRows.map Grid.ofRows
private theorem box11391_9_gram10_right_eq : splitChild? row11391Orientation.signs box11391_9_gram10_run0 0 0 5 10 (92379220116636) true = box11391_9_gram10_right := by decide +kernel

private def box11391_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_9_gram11_run0 : Option (Grid 12) := box11391_9_gram11_run0Rows.map Grid.ofRows
private theorem box11391_9_gram11_run0_eq : (box11391_9_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_9_gram11_run0 := by decide +kernel

private theorem box11391_9_gram11_run : box11391_9_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_9_gram11_run0 :=
  box11391_9_gram11_run0_eq

def box11391_9_gram11 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_9_gram11_checked : box11391_9_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram11_run (by decide +kernel)

private def box11391_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_9_gram12_run0 : Option (Grid 12) := box11391_9_gram12_run0Rows.map Grid.ofRows
private theorem box11391_9_gram12_run0_eq : (box11391_9_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_9_gram12_run0 := by decide +kernel

private theorem box11391_9_gram12_run : box11391_9_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_9_gram12_run0 :=
  box11391_9_gram12_run0_eq

def box11391_9_gram12 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_9_gram12_checked : box11391_9_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram12_run (by decide +kernel)

def box11391_9_gram10 : Tree 12 := .split 1 0xb875 5 10 (92379220116636) box11391_9_gram11 box11391_9_gram12
private theorem box11391_9_gram10_checked : box11391_9_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram10_run box11391_9_gram10_left_eq box11391_9_gram10_right_eq box11391_9_gram11_checked box11391_9_gram12_checked

def box11391_9_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-149406893382079) box11391_9_gram9 box11391_9_gram10
private theorem box11391_9_gram8_checked : box11391_9_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram8_run box11391_9_gram8_left_eq box11391_9_gram8_right_eq box11391_9_gram9_checked box11391_9_gram10_checked

def box11391_9_gram2 : Tree 12 := .split 2 0x875353b7 5 10 (69358615698395) box11391_9_gram3 box11391_9_gram8
private theorem box11391_9_gram2_checked : box11391_9_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram2_run box11391_9_gram2_left_eq box11391_9_gram2_right_eq box11391_9_gram3_checked box11391_9_gram8_checked

private theorem box11391_9_gram13_run : box11391_9_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram1_right

private def box11391_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram1_right 0 0 5 10 (69358615698395) false).map Grid.toRows)
private def box11391_9_gram13_left : Option (Grid 12) := box11391_9_gram13_leftRows.map Grid.ofRows
private theorem box11391_9_gram13_left_eq : splitChild? row11391Orientation.signs box11391_9_gram1_right 0 0 5 10 (69358615698395) false = box11391_9_gram13_left := by decide +kernel

private def box11391_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram1_right 0 0 5 10 (69358615698395) true).map Grid.toRows)
private def box11391_9_gram13_right : Option (Grid 12) := box11391_9_gram13_rightRows.map Grid.ofRows
private theorem box11391_9_gram13_right_eq : splitChild? row11391Orientation.signs box11391_9_gram1_right 0 0 5 10 (69358615698395) true = box11391_9_gram13_right := by decide +kernel

private def box11391_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_9_gram14_run0 : Option (Grid 12) := box11391_9_gram14_run0Rows.map Grid.ofRows
private theorem box11391_9_gram14_run0_eq : (box11391_9_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_9_gram14_run0 := by decide +kernel

private theorem box11391_9_gram14_run : box11391_9_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_9_gram14_run0 :=
  box11391_9_gram14_run0_eq

private def box11391_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram14_run0 0 0 5 11 (-66023917216142) false).map Grid.toRows)
private def box11391_9_gram14_left : Option (Grid 12) := box11391_9_gram14_leftRows.map Grid.ofRows
private theorem box11391_9_gram14_left_eq : splitChild? row11391Orientation.signs box11391_9_gram14_run0 0 0 5 11 (-66023917216142) false = box11391_9_gram14_left := by decide +kernel

private def box11391_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram14_run0 0 0 5 11 (-66023917216142) true).map Grid.toRows)
private def box11391_9_gram14_right : Option (Grid 12) := box11391_9_gram14_rightRows.map Grid.ofRows
private theorem box11391_9_gram14_right_eq : splitChild? row11391Orientation.signs box11391_9_gram14_run0 0 0 5 11 (-66023917216142) true = box11391_9_gram14_right := by decide +kernel

private def box11391_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram14_left.bind (run row11391Orientation.signs 10 0x86a998a686a9a2b698a6b27686a998a686a565ba))).map Grid.toRows)
private def box11391_9_gram15_run0 : Option (Grid 12) := box11391_9_gram15_run0Rows.map Grid.ofRows
private theorem box11391_9_gram15_run0_eq : (box11391_9_gram14_left.bind (run row11391Orientation.signs 10 0x86a998a686a9a2b698a6b27686a998a686a565ba)) = box11391_9_gram15_run0 := by decide +kernel

private theorem box11391_9_gram15_run : box11391_9_gram14_left.bind (run row11391Orientation.signs 10 0x86a998a686a9a2b698a6b27686a998a686a565ba) = box11391_9_gram15_run0 :=
  box11391_9_gram15_run0_eq

private def box11391_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram15_run0 0 0 5 10 (46338011280154) false).map Grid.toRows)
private def box11391_9_gram15_left : Option (Grid 12) := box11391_9_gram15_leftRows.map Grid.ofRows
private theorem box11391_9_gram15_left_eq : splitChild? row11391Orientation.signs box11391_9_gram15_run0 0 0 5 10 (46338011280154) false = box11391_9_gram15_left := by decide +kernel

private def box11391_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram15_run0 0 0 5 10 (46338011280154) true).map Grid.toRows)
private def box11391_9_gram15_right : Option (Grid 12) := box11391_9_gram15_rightRows.map Grid.ofRows
private theorem box11391_9_gram15_right_eq : splitChild? row11391Orientation.signs box11391_9_gram15_run0 0 0 5 10 (46338011280154) true = box11391_9_gram15_right := by decide +kernel

private def box11391_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram15_left.bind (run row11391Orientation.signs 25 0x98b6b8a698a6b87587b486ba86a9b4a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_9_gram16_run0 : Option (Grid 12) := box11391_9_gram16_run0Rows.map Grid.ofRows
private theorem box11391_9_gram16_run0_eq : (box11391_9_gram15_left.bind (run row11391Orientation.signs 25 0x98b6b8a698a6b87587b486ba86a9b4a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5)) = box11391_9_gram16_run0 := by decide +kernel

private theorem box11391_9_gram16_run : box11391_9_gram15_left.bind (run row11391Orientation.signs 25 0x98b6b8a698a6b87587b486ba86a9b4a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5) = box11391_9_gram16_run0 :=
  box11391_9_gram16_run0_eq

def box11391_9_gram16 : Tree 12 := .close 25 0x98b6b8a698a6b87587b486ba86a9b4a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5
private theorem box11391_9_gram16_checked : box11391_9_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram16_run (by decide +kernel)

private def box11391_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram15_right.bind (run row11391Orientation.signs 21 0x86ba86a9b875879298bab5a8b8a6b89686a998bab896b8a986a998a697b586a5b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_9_gram17_run0 : Option (Grid 12) := box11391_9_gram17_run0Rows.map Grid.ofRows
private theorem box11391_9_gram17_run0_eq : (box11391_9_gram15_right.bind (run row11391Orientation.signs 21 0x86ba86a9b875879298bab5a8b8a6b89686a998bab896b8a986a998a697b586a5b875873295ba65ba82a5)) = box11391_9_gram17_run0 := by decide +kernel

private theorem box11391_9_gram17_run : box11391_9_gram15_right.bind (run row11391Orientation.signs 21 0x86ba86a9b875879298bab5a8b8a6b89686a998bab896b8a986a998a697b586a5b875873295ba65ba82a5) = box11391_9_gram17_run0 :=
  box11391_9_gram17_run0_eq

def box11391_9_gram17 : Tree 12 := .close 21 0x86ba86a9b875879298bab5a8b8a6b89686a998bab896b8a986a998a697b586a5b875873295ba65ba82a5
private theorem box11391_9_gram17_checked : box11391_9_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram17_run (by decide +kernel)

def box11391_9_gram15 : Tree 12 := .split 10 0x86a998a686a9a2b698a6b27686a998a686a565ba 5 10 (46338011280154) box11391_9_gram16 box11391_9_gram17
private theorem box11391_9_gram15_checked : box11391_9_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram15_run box11391_9_gram15_left_eq box11391_9_gram15_right_eq box11391_9_gram16_checked box11391_9_gram17_checked

private def box11391_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram14_right.bind (run row11391Orientation.signs 32 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285b8a6b896b27682a576b986a997b6a2b698a6a796b27676b986a997b698a676b9b8a986a997b698a676b986a9a7b697b698a697b586a595ba65ba76b997b5b8a5))).map Grid.toRows)
private def box11391_9_gram18_run0 : Option (Grid 12) := box11391_9_gram18_run0Rows.map Grid.ofRows
private theorem box11391_9_gram18_run0_eq : (box11391_9_gram14_right.bind (run row11391Orientation.signs 32 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285b8a6b896b27682a576b986a997b6a2b698a6a796b27676b986a997b698a676b9b8a986a997b698a676b986a9a7b697b698a697b586a595ba65ba76b997b5b8a5)) = box11391_9_gram18_run0 := by decide +kernel

private def box11391_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram18_run0.bind (run row11391Orientation.signs 32 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285))).map Grid.toRows)
private def box11391_9_gram18_run32 : Option (Grid 12) := box11391_9_gram18_run32Rows.map Grid.ofRows
private theorem box11391_9_gram18_run32_eq : (box11391_9_gram18_run0.bind (run row11391Orientation.signs 32 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285)) = box11391_9_gram18_run32 := by decide +kernel

private def box11391_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram18_run32.bind (run row11391Orientation.signs 1 0xa7b9))).map Grid.toRows)
private def box11391_9_gram18_run64 : Option (Grid 12) := box11391_9_gram18_run64Rows.map Grid.ofRows
private theorem box11391_9_gram18_run64_eq : (box11391_9_gram18_run32.bind (run row11391Orientation.signs 1 0xa7b9)) = box11391_9_gram18_run64 := by decide +kernel

private theorem box11391_9_gram18_run : box11391_9_gram14_right.bind (run row11391Orientation.signs 65 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285b8a6b896b27682a576b986a997b6a2b698a6a796b27676b986a997b698a676b9b8a986a997b698a676b986a9a7b697b698a697b586a595ba65ba76b997b5b8a5) = box11391_9_gram18_run64 :=
  run_from_eq row11391Orientation.signs 32 33 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285b8a6b896b27682a576b986a997b6a2b698a6a796b27676b986a997b698a676b9b8a986a997b698a676b986a9a7b697b698a697b586a595ba65ba76b997b5b8a5 box11391_9_gram18_run0_eq (run_from_eq row11391Orientation.signs 32 1 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285 box11391_9_gram18_run32_eq (box11391_9_gram18_run64_eq))

private def box11391_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram18_run64 0 0 5 10 (46338011280154) false).map Grid.toRows)
private def box11391_9_gram18_left : Option (Grid 12) := box11391_9_gram18_leftRows.map Grid.ofRows
private theorem box11391_9_gram18_left_eq : splitChild? row11391Orientation.signs box11391_9_gram18_run64 0 0 5 10 (46338011280154) false = box11391_9_gram18_left := by decide +kernel

private def box11391_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram18_run64 0 0 5 10 (46338011280154) true).map Grid.toRows)
private def box11391_9_gram18_right : Option (Grid 12) := box11391_9_gram18_rightRows.map Grid.ofRows
private theorem box11391_9_gram18_right_eq : splitChild? row11391Orientation.signs box11391_9_gram18_run64 0 0 5 10 (46338011280154) true = box11391_9_gram18_right := by decide +kernel

private def box11391_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram18_left.bind (run row11391Orientation.signs 5 0x52baa2b6b2a6a2b5b2a5))).map Grid.toRows)
private def box11391_9_gram19_run0 : Option (Grid 12) := box11391_9_gram19_run0Rows.map Grid.ofRows
private theorem box11391_9_gram19_run0_eq : (box11391_9_gram18_left.bind (run row11391Orientation.signs 5 0x52baa2b6b2a6a2b5b2a5)) = box11391_9_gram19_run0 := by decide +kernel

private theorem box11391_9_gram19_run : box11391_9_gram18_left.bind (run row11391Orientation.signs 5 0x52baa2b6b2a6a2b5b2a5) = box11391_9_gram19_run0 :=
  box11391_9_gram19_run0_eq

def box11391_9_gram19 : Tree 12 := .close 5 0x52baa2b6b2a6a2b5b2a5
private theorem box11391_9_gram19_checked : box11391_9_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram19_run (by decide +kernel)

private def box11391_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram18_right.bind (run row11391Orientation.signs 18 0x975297ba95ba72baa7b9a2b7b5a7b2a797b6a2b692b697a6b276b2a572a5a785b5a28792))).map Grid.toRows)
private def box11391_9_gram20_run0 : Option (Grid 12) := box11391_9_gram20_run0Rows.map Grid.ofRows
private theorem box11391_9_gram20_run0_eq : (box11391_9_gram18_right.bind (run row11391Orientation.signs 18 0x975297ba95ba72baa7b9a2b7b5a7b2a797b6a2b692b697a6b276b2a572a5a785b5a28792)) = box11391_9_gram20_run0 := by decide +kernel

private theorem box11391_9_gram20_run : box11391_9_gram18_right.bind (run row11391Orientation.signs 18 0x975297ba95ba72baa7b9a2b7b5a7b2a797b6a2b692b697a6b276b2a572a5a785b5a28792) = box11391_9_gram20_run0 :=
  box11391_9_gram20_run0_eq

def box11391_9_gram20 : Tree 12 := .close 18 0x975297ba95ba72baa7b9a2b7b5a7b2a797b6a2b692b697a6b276b2a572a5a785b5a28792
private theorem box11391_9_gram20_checked : box11391_9_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram20_run (by decide +kernel)

def box11391_9_gram18 : Tree 12 := .split 65 0xa7b976b997b6a2b692b698a6b27697b5b2a576b986a995b797b6a2b698a6b2a582a576b986a9a2b698a6b2a597b6a2b6b2a576b986a997b6a2b698a6b2a5a2b6b285b8a6b896b27682a576b986a997b6a2b698a6a796b27676b986a997b698a676b9b8a986a997b698a676b986a9a7b697b698a697b586a595ba65ba76b997b5b8a5 5 10 (46338011280154) box11391_9_gram19 box11391_9_gram20
private theorem box11391_9_gram18_checked : box11391_9_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram18_run box11391_9_gram18_left_eq box11391_9_gram18_right_eq box11391_9_gram19_checked box11391_9_gram20_checked

def box11391_9_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-66023917216142) box11391_9_gram15 box11391_9_gram18
private theorem box11391_9_gram14_checked : box11391_9_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram14_run box11391_9_gram14_left_eq box11391_9_gram14_right_eq box11391_9_gram15_checked box11391_9_gram18_checked

private theorem box11391_9_gram21_run : box11391_9_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram13_right

private def box11391_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram13_right 0 0 5 11 (-66023917216142) false).map Grid.toRows)
private def box11391_9_gram21_left : Option (Grid 12) := box11391_9_gram21_leftRows.map Grid.ofRows
private theorem box11391_9_gram21_left_eq : splitChild? row11391Orientation.signs box11391_9_gram13_right 0 0 5 11 (-66023917216142) false = box11391_9_gram21_left := by decide +kernel

private def box11391_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram13_right 0 0 5 11 (-66023917216142) true).map Grid.toRows)
private def box11391_9_gram21_right : Option (Grid 12) := box11391_9_gram21_rightRows.map Grid.ofRows
private theorem box11391_9_gram21_right_eq : splitChild? row11391Orientation.signs box11391_9_gram13_right 0 0 5 11 (-66023917216142) true = box11391_9_gram21_right := by decide +kernel

private theorem box11391_9_gram22_run : box11391_9_gram21_left.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram21_left :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram21_left

private def box11391_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram21_left 0 0 5 10 (92379220116636) false).map Grid.toRows)
private def box11391_9_gram22_left : Option (Grid 12) := box11391_9_gram22_leftRows.map Grid.ofRows
private theorem box11391_9_gram22_left_eq : splitChild? row11391Orientation.signs box11391_9_gram21_left 0 0 5 10 (92379220116636) false = box11391_9_gram22_left := by decide +kernel

private def box11391_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram21_left 0 0 5 10 (92379220116636) true).map Grid.toRows)
private def box11391_9_gram22_right : Option (Grid 12) := box11391_9_gram22_rightRows.map Grid.ofRows
private theorem box11391_9_gram22_right_eq : splitChild? row11391Orientation.signs box11391_9_gram21_left 0 0 5 10 (92379220116636) true = box11391_9_gram22_right := by decide +kernel

private def box11391_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba))).map Grid.toRows)
private def box11391_9_gram23_run0 : Option (Grid 12) := box11391_9_gram23_run0Rows.map Grid.ofRows
private theorem box11391_9_gram23_run0_eq : (box11391_9_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba)) = box11391_9_gram23_run0 := by decide +kernel

private theorem box11391_9_gram23_run : box11391_9_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba) = box11391_9_gram23_run0 :=
  box11391_9_gram23_run0_eq

def box11391_9_gram23 : Tree 12 := .close 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba
private theorem box11391_9_gram23_checked : box11391_9_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram23_run (by decide +kernel)

private def box11391_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram22_right.bind (run row11391Orientation.signs 6 0x98a686a5875395ba65ba53a8))).map Grid.toRows)
private def box11391_9_gram24_run0 : Option (Grid 12) := box11391_9_gram24_run0Rows.map Grid.ofRows
private theorem box11391_9_gram24_run0_eq : (box11391_9_gram22_right.bind (run row11391Orientation.signs 6 0x98a686a5875395ba65ba53a8)) = box11391_9_gram24_run0 := by decide +kernel

private theorem box11391_9_gram24_run : box11391_9_gram22_right.bind (run row11391Orientation.signs 6 0x98a686a5875395ba65ba53a8) = box11391_9_gram24_run0 :=
  box11391_9_gram24_run0_eq

private def box11391_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram24_run0 0 0 5 11 (-87377172393256) false).map Grid.toRows)
private def box11391_9_gram24_left : Option (Grid 12) := box11391_9_gram24_leftRows.map Grid.ofRows
private theorem box11391_9_gram24_left_eq : splitChild? row11391Orientation.signs box11391_9_gram24_run0 0 0 5 11 (-87377172393256) false = box11391_9_gram24_left := by decide +kernel

private def box11391_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram24_run0 0 0 5 11 (-87377172393256) true).map Grid.toRows)
private def box11391_9_gram24_right : Option (Grid 12) := box11391_9_gram24_rightRows.map Grid.ofRows
private theorem box11391_9_gram24_right_eq : splitChild? row11391Orientation.signs box11391_9_gram24_run0 0 0 5 11 (-87377172393256) true = box11391_9_gram24_right := by decide +kernel

private def box11391_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875))).map Grid.toRows)
private def box11391_9_gram25_run0 : Option (Grid 12) := box11391_9_gram25_run0Rows.map Grid.ofRows
private theorem box11391_9_gram25_run0_eq : (box11391_9_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875)) = box11391_9_gram25_run0 := by decide +kernel

private theorem box11391_9_gram25_run : box11391_9_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875) = box11391_9_gram25_run0 :=
  box11391_9_gram25_run0_eq

def box11391_9_gram25 : Tree 12 := .close 4 0xb98686b5b8a5b875
private theorem box11391_9_gram25_checked : box11391_9_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram25_run (by decide +kernel)

private def box11391_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram24_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5))).map Grid.toRows)
private def box11391_9_gram26_run0 : Option (Grid 12) := box11391_9_gram26_run0Rows.map Grid.ofRows
private theorem box11391_9_gram26_run0_eq : (box11391_9_gram24_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5)) = box11391_9_gram26_run0 := by decide +kernel

private theorem box11391_9_gram26_run : box11391_9_gram24_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5) = box11391_9_gram26_run0 :=
  box11391_9_gram26_run0_eq

def box11391_9_gram26 : Tree 12 := .close 9 0xb98686b5b8a586a5b875876465ba76b997b5
private theorem box11391_9_gram26_checked : box11391_9_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram26_run (by decide +kernel)

def box11391_9_gram24 : Tree 12 := .split 6 0x98a686a5875395ba65ba53a8 5 11 (-87377172393256) box11391_9_gram25 box11391_9_gram26
private theorem box11391_9_gram24_checked : box11391_9_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram24_run box11391_9_gram24_left_eq box11391_9_gram24_right_eq box11391_9_gram25_checked box11391_9_gram26_checked

def box11391_9_gram22 : Tree 12 := .split 0 0x0 5 10 (92379220116636) box11391_9_gram23 box11391_9_gram24
private theorem box11391_9_gram22_checked : box11391_9_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram22_run box11391_9_gram22_left_eq box11391_9_gram22_right_eq box11391_9_gram23_checked box11391_9_gram24_checked

private def box11391_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram21_right.bind (run row11391Orientation.signs 17 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b595ba))).map Grid.toRows)
private def box11391_9_gram27_run0 : Option (Grid 12) := box11391_9_gram27_run0Rows.map Grid.ofRows
private theorem box11391_9_gram27_run0_eq : (box11391_9_gram21_right.bind (run row11391Orientation.signs 17 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b595ba)) = box11391_9_gram27_run0 := by decide +kernel

private theorem box11391_9_gram27_run : box11391_9_gram21_right.bind (run row11391Orientation.signs 17 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b595ba) = box11391_9_gram27_run0 :=
  box11391_9_gram27_run0_eq

private def box11391_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram27_run0 0 0 5 10 (92379220116636) false).map Grid.toRows)
private def box11391_9_gram27_left : Option (Grid 12) := box11391_9_gram27_leftRows.map Grid.ofRows
private theorem box11391_9_gram27_left_eq : splitChild? row11391Orientation.signs box11391_9_gram27_run0 0 0 5 10 (92379220116636) false = box11391_9_gram27_left := by decide +kernel

private def box11391_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram27_run0 0 0 5 10 (92379220116636) true).map Grid.toRows)
private def box11391_9_gram27_right : Option (Grid 12) := box11391_9_gram27_rightRows.map Grid.ofRows
private theorem box11391_9_gram27_right_eq : splitChild? row11391Orientation.signs box11391_9_gram27_run0 0 0 5 10 (92379220116636) true = box11391_9_gram27_right := by decide +kernel

private def box11391_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram27_left.bind (run row11391Orientation.signs 28 0xa75272baa7b9b2a9a2b797b672b6b276b2a5a78597a287a2a79276b9a2b692b697b5b2a582a5a785a265873295ba65baa2b6b276a7b582a5))).map Grid.toRows)
private def box11391_9_gram28_run0 : Option (Grid 12) := box11391_9_gram28_run0Rows.map Grid.ofRows
private theorem box11391_9_gram28_run0_eq : (box11391_9_gram27_left.bind (run row11391Orientation.signs 28 0xa75272baa7b9b2a9a2b797b672b6b276b2a5a78597a287a2a79276b9a2b692b697b5b2a582a5a785a265873295ba65baa2b6b276a7b582a5)) = box11391_9_gram28_run0 := by decide +kernel

private theorem box11391_9_gram28_run : box11391_9_gram27_left.bind (run row11391Orientation.signs 28 0xa75272baa7b9b2a9a2b797b672b6b276b2a5a78597a287a2a79276b9a2b692b697b5b2a582a5a785a265873295ba65baa2b6b276a7b582a5) = box11391_9_gram28_run0 :=
  box11391_9_gram28_run0_eq

def box11391_9_gram28 : Tree 12 := .close 28 0xa75272baa7b9b2a9a2b797b672b6b276b2a5a78597a287a2a79276b9a2b692b697b5b2a582a5a785a265873295ba65baa2b6b276a7b582a5
private theorem box11391_9_gram28_checked : box11391_9_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram28_run (by decide +kernel)

private def box11391_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram27_right.bind (run row11391Orientation.signs 32 0x97baa7b997b6a78597a287a2a79276ba76b9a2b692b672b6b2a5a78597a287a2a79297b6a2b692b6b2a582a5a785a265875365ba76b953a897b6a2b6b276a7b5))).map Grid.toRows)
private def box11391_9_gram29_run0 : Option (Grid 12) := box11391_9_gram29_run0Rows.map Grid.ofRows
private theorem box11391_9_gram29_run0_eq : (box11391_9_gram27_right.bind (run row11391Orientation.signs 32 0x97baa7b997b6a78597a287a2a79276ba76b9a2b692b672b6b2a5a78597a287a2a79297b6a2b692b6b2a582a5a785a265875365ba76b953a897b6a2b6b276a7b5)) = box11391_9_gram29_run0 := by decide +kernel

private theorem box11391_9_gram29_run : box11391_9_gram27_right.bind (run row11391Orientation.signs 32 0x97baa7b997b6a78597a287a2a79276ba76b9a2b692b672b6b2a5a78597a287a2a79297b6a2b692b6b2a582a5a785a265875365ba76b953a897b6a2b6b276a7b5) = box11391_9_gram29_run0 :=
  box11391_9_gram29_run0_eq

def box11391_9_gram29 : Tree 12 := .close 32 0x97baa7b997b6a78597a287a2a79276ba76b9a2b692b672b6b2a5a78597a287a2a79297b6a2b692b6b2a582a5a785a265875365ba76b953a897b6a2b6b276a7b5
private theorem box11391_9_gram29_checked : box11391_9_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram29_run (by decide +kernel)

def box11391_9_gram27 : Tree 12 := .split 17 0x76b997b676b997b676b997b676b997b676b997b676b997b676b997b676b997b595ba 5 10 (92379220116636) box11391_9_gram28 box11391_9_gram29
private theorem box11391_9_gram27_checked : box11391_9_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram27_run box11391_9_gram27_left_eq box11391_9_gram27_right_eq box11391_9_gram28_checked box11391_9_gram29_checked

def box11391_9_gram21 : Tree 12 := .split 0 0x0 5 11 (-66023917216142) box11391_9_gram22 box11391_9_gram27
private theorem box11391_9_gram21_checked : box11391_9_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram21_run box11391_9_gram21_left_eq box11391_9_gram21_right_eq box11391_9_gram22_checked box11391_9_gram27_checked

def box11391_9_gram13 : Tree 12 := .split 0 0x0 5 10 (69358615698395) box11391_9_gram14 box11391_9_gram21
private theorem box11391_9_gram13_checked : box11391_9_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram13_run box11391_9_gram13_left_eq box11391_9_gram13_right_eq box11391_9_gram14_checked box11391_9_gram21_checked

def box11391_9_gram1 : Tree 12 := .split 0 0x0 5 11 (-108730427570369) box11391_9_gram2 box11391_9_gram13
private theorem box11391_9_gram1_checked : box11391_9_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram1_run box11391_9_gram1_left_eq box11391_9_gram1_right_eq box11391_9_gram2_checked box11391_9_gram13_checked

private def box11391_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8))).map Grid.toRows)
private def box11391_9_gram30_run0 : Option (Grid 12) := box11391_9_gram30_run0Rows.map Grid.ofRows
private theorem box11391_9_gram30_run0_eq : (box11391_9_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8)) = box11391_9_gram30_run0 := by decide +kernel

private theorem box11391_9_gram30_run : box11391_9_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8) = box11391_9_gram30_run0 :=
  box11391_9_gram30_run0_eq

private def box11391_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_run0 0 0 5 11 (-115399824534878) false).map Grid.toRows)
private def box11391_9_gram30_left : Option (Grid 12) := box11391_9_gram30_leftRows.map Grid.ofRows
private theorem box11391_9_gram30_left_eq : splitChild? row11391Orientation.signs box11391_9_gram30_run0 0 0 5 11 (-115399824534878) false = box11391_9_gram30_left := by decide +kernel

private def box11391_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_run0 0 0 5 11 (-115399824534878) true).map Grid.toRows)
private def box11391_9_gram30_right : Option (Grid 12) := box11391_9_gram30_rightRows.map Grid.ofRows
private theorem box11391_9_gram30_right_eq : splitChild? row11391Orientation.signs box11391_9_gram30_run0 0 0 5 11 (-115399824534878) true = box11391_9_gram30_right := by decide +kernel

private theorem box11391_9_gram31_run : box11391_9_gram30_left.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram30_left :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram30_left

private def box11391_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_left 0 0 5 10 (161441033371359) false).map Grid.toRows)
private def box11391_9_gram31_left : Option (Grid 12) := box11391_9_gram31_leftRows.map Grid.ofRows
private theorem box11391_9_gram31_left_eq : splitChild? row11391Orientation.signs box11391_9_gram30_left 0 0 5 10 (161441033371359) false = box11391_9_gram31_left := by decide +kernel

private def box11391_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_left 0 0 5 10 (161441033371359) true).map Grid.toRows)
private def box11391_9_gram31_right : Option (Grid 12) := box11391_9_gram31_rightRows.map Grid.ofRows
private theorem box11391_9_gram31_right_eq : splitChild? row11391Orientation.signs box11391_9_gram30_left 0 0 5 10 (161441033371359) true = box11391_9_gram31_right := by decide +kernel

private def box11391_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5))).map Grid.toRows)
private def box11391_9_gram32_run0 : Option (Grid 12) := box11391_9_gram32_run0Rows.map Grid.ofRows
private theorem box11391_9_gram32_run0_eq : (box11391_9_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5)) = box11391_9_gram32_run0 := by decide +kernel

private theorem box11391_9_gram32_run : box11391_9_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5) = box11391_9_gram32_run0 :=
  box11391_9_gram32_run0_eq

private def box11391_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram32_run0 0 0 5 11 (-161441033371360) false).map Grid.toRows)
private def box11391_9_gram32_left : Option (Grid 12) := box11391_9_gram32_leftRows.map Grid.ofRows
private theorem box11391_9_gram32_left_eq : splitChild? row11391Orientation.signs box11391_9_gram32_run0 0 0 5 11 (-161441033371360) false = box11391_9_gram32_left := by decide +kernel

private def box11391_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram32_run0 0 0 5 11 (-161441033371360) true).map Grid.toRows)
private def box11391_9_gram32_right : Option (Grid 12) := box11391_9_gram32_rightRows.map Grid.ofRows
private theorem box11391_9_gram32_right_eq : splitChild? row11391Orientation.signs box11391_9_gram32_run0 0 0 5 11 (-161441033371360) true = box11391_9_gram32_right := by decide +kernel

private def box11391_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram32_left.bind (run row11391Orientation.signs 7 0x812082baa2b8a2b582b5b875b275))).map Grid.toRows)
private def box11391_9_gram33_run0 : Option (Grid 12) := box11391_9_gram33_run0Rows.map Grid.ofRows
private theorem box11391_9_gram33_run0_eq : (box11391_9_gram32_left.bind (run row11391Orientation.signs 7 0x812082baa2b8a2b582b5b875b275)) = box11391_9_gram33_run0 := by decide +kernel

private theorem box11391_9_gram33_run : box11391_9_gram32_left.bind (run row11391Orientation.signs 7 0x812082baa2b8a2b582b5b875b275) = box11391_9_gram33_run0 :=
  box11391_9_gram33_run0_eq

def box11391_9_gram33 : Tree 12 := .close 7 0x812082baa2b8a2b582b5b875b275
private theorem box11391_9_gram33_checked : box11391_9_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram33_run (by decide +kernel)

private def box11391_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875))).map Grid.toRows)
private def box11391_9_gram34_run0 : Option (Grid 12) := box11391_9_gram34_run0Rows.map Grid.ofRows
private theorem box11391_9_gram34_run0_eq : (box11391_9_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875)) = box11391_9_gram34_run0 := by decide +kernel

private theorem box11391_9_gram34_run : box11391_9_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875) = box11391_9_gram34_run0 :=
  box11391_9_gram34_run0_eq

private def box11391_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram34_run0 0 0 5 10 (138420428953118) false).map Grid.toRows)
private def box11391_9_gram34_left : Option (Grid 12) := box11391_9_gram34_leftRows.map Grid.ofRows
private theorem box11391_9_gram34_left_eq : splitChild? row11391Orientation.signs box11391_9_gram34_run0 0 0 5 10 (138420428953118) false = box11391_9_gram34_left := by decide +kernel

private def box11391_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram34_run0 0 0 5 10 (138420428953118) true).map Grid.toRows)
private def box11391_9_gram34_right : Option (Grid 12) := box11391_9_gram34_rightRows.map Grid.ofRows
private theorem box11391_9_gram34_right_eq : splitChild? row11391Orientation.signs box11391_9_gram34_run0 0 0 5 10 (138420428953118) true = box11391_9_gram34_right := by decide +kernel

private def box11391_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_9_gram35_run0 : Option (Grid 12) := box11391_9_gram35_run0Rows.map Grid.ofRows
private theorem box11391_9_gram35_run0_eq : (box11391_9_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_9_gram35_run0 := by decide +kernel

private theorem box11391_9_gram35_run : box11391_9_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_9_gram35_run0 :=
  box11391_9_gram35_run0_eq

def box11391_9_gram35 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_9_gram35_checked : box11391_9_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram35_run (by decide +kernel)

private def box11391_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a785a485b475875353a874a5a785))).map Grid.toRows)
private def box11391_9_gram36_run0 : Option (Grid 12) := box11391_9_gram36_run0Rows.map Grid.ofRows
private theorem box11391_9_gram36_run0_eq : (box11391_9_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a785a485b475875353a874a5a785)) = box11391_9_gram36_run0 := by decide +kernel

private theorem box11391_9_gram36_run : box11391_9_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a785a485b475875353a874a5a785) = box11391_9_gram36_run0 :=
  box11391_9_gram36_run0_eq

def box11391_9_gram36 : Tree 12 := .close 9 0xa4b7b4a7a785a485b475875353a874a5a785
private theorem box11391_9_gram36_checked : box11391_9_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram36_run (by decide +kernel)

def box11391_9_gram34 : Tree 12 := .split 2 0x74b5b875 5 10 (138420428953118) box11391_9_gram35 box11391_9_gram36
private theorem box11391_9_gram34_checked : box11391_9_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram34_run box11391_9_gram34_left_eq box11391_9_gram34_right_eq box11391_9_gram35_checked box11391_9_gram36_checked

def box11391_9_gram32 : Tree 12 := .split 4 0x875365ba53a882a5 5 11 (-161441033371360) box11391_9_gram33 box11391_9_gram34
private theorem box11391_9_gram32_checked : box11391_9_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram32_run box11391_9_gram32_left_eq box11391_9_gram32_right_eq box11391_9_gram33_checked box11391_9_gram34_checked

private def box11391_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram31_right.bind (run row11391Orientation.signs 13 0xa4b8a4b6b896b875b47598a486a4b5a474bab4a574a5a785a485))).map Grid.toRows)
private def box11391_9_gram37_run0 : Option (Grid 12) := box11391_9_gram37_run0Rows.map Grid.ofRows
private theorem box11391_9_gram37_run0_eq : (box11391_9_gram31_right.bind (run row11391Orientation.signs 13 0xa4b8a4b6b896b875b47598a486a4b5a474bab4a574a5a785a485)) = box11391_9_gram37_run0 := by decide +kernel

private theorem box11391_9_gram37_run : box11391_9_gram31_right.bind (run row11391Orientation.signs 13 0xa4b8a4b6b896b875b47598a486a4b5a474bab4a574a5a785a485) = box11391_9_gram37_run0 :=
  box11391_9_gram37_run0_eq

def box11391_9_gram37 : Tree 12 := .close 13 0xa4b8a4b6b896b875b47598a486a4b5a474bab4a574a5a785a485
private theorem box11391_9_gram37_checked : box11391_9_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram37_run (by decide +kernel)

def box11391_9_gram31 : Tree 12 := .split 0 0x0 5 10 (161441033371359) box11391_9_gram32 box11391_9_gram37
private theorem box11391_9_gram31_checked : box11391_9_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram31_run box11391_9_gram31_left_eq box11391_9_gram31_right_eq box11391_9_gram32_checked box11391_9_gram37_checked

private theorem box11391_9_gram38_run : box11391_9_gram30_right.bind (run row11391Orientation.signs 0 0x0) = box11391_9_gram30_right :=
  run_from_zero row11391Orientation.signs 0 box11391_9_gram30_right

private def box11391_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_right 0 0 5 11 (-69358615698396) false).map Grid.toRows)
private def box11391_9_gram38_left : Option (Grid 12) := box11391_9_gram38_leftRows.map Grid.ofRows
private theorem box11391_9_gram38_left_eq : splitChild? row11391Orientation.signs box11391_9_gram30_right 0 0 5 11 (-69358615698396) false = box11391_9_gram38_left := by decide +kernel

private def box11391_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram30_right 0 0 5 11 (-69358615698396) true).map Grid.toRows)
private def box11391_9_gram38_right : Option (Grid 12) := box11391_9_gram38_rightRows.map Grid.ofRows
private theorem box11391_9_gram38_right_eq : splitChild? row11391Orientation.signs box11391_9_gram30_right 0 0 5 11 (-69358615698396) true = box11391_9_gram38_right := by decide +kernel

private def box11391_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9))).map Grid.toRows)
private def box11391_9_gram39_run0 : Option (Grid 12) := box11391_9_gram39_run0Rows.map Grid.ofRows
private theorem box11391_9_gram39_run0_eq : (box11391_9_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9)) = box11391_9_gram39_run0 := by decide +kernel

private theorem box11391_9_gram39_run : box11391_9_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9) = box11391_9_gram39_run0 :=
  box11391_9_gram39_run0_eq

private def box11391_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram39_run0 0 0 5 10 (152741591864332) false).map Grid.toRows)
private def box11391_9_gram39_left : Option (Grid 12) := box11391_9_gram39_leftRows.map Grid.ofRows
private theorem box11391_9_gram39_left_eq : splitChild? row11391Orientation.signs box11391_9_gram39_run0 0 0 5 10 (152741591864332) false = box11391_9_gram39_left := by decide +kernel

private def box11391_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram39_run0 0 0 5 10 (152741591864332) true).map Grid.toRows)
private def box11391_9_gram39_right : Option (Grid 12) := box11391_9_gram39_rightRows.map Grid.ofRows
private theorem box11391_9_gram39_right_eq : splitChild? row11391Orientation.signs box11391_9_gram39_run0 0 0 5 10 (152741591864332) true = box11391_9_gram39_right := by decide +kernel

private def box11391_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram39_left.bind (run row11391Orientation.signs 6 0x86a5875395ba65ba53a882a5))).map Grid.toRows)
private def box11391_9_gram40_run0 : Option (Grid 12) := box11391_9_gram40_run0Rows.map Grid.ofRows
private theorem box11391_9_gram40_run0_eq : (box11391_9_gram39_left.bind (run row11391Orientation.signs 6 0x86a5875395ba65ba53a882a5)) = box11391_9_gram40_run0 := by decide +kernel

private theorem box11391_9_gram40_run : box11391_9_gram39_left.bind (run row11391Orientation.signs 6 0x86a5875395ba65ba53a882a5) = box11391_9_gram40_run0 :=
  box11391_9_gram40_run0_eq

private def box11391_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram40_run0 0 0 5 11 (-92379220116637) false).map Grid.toRows)
private def box11391_9_gram40_left : Option (Grid 12) := box11391_9_gram40_leftRows.map Grid.ofRows
private theorem box11391_9_gram40_left_eq : splitChild? row11391Orientation.signs box11391_9_gram40_run0 0 0 5 11 (-92379220116637) false = box11391_9_gram40_left := by decide +kernel

private def box11391_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram40_run0 0 0 5 11 (-92379220116637) true).map Grid.toRows)
private def box11391_9_gram40_right : Option (Grid 12) := box11391_9_gram40_rightRows.map Grid.ofRows
private theorem box11391_9_gram40_right_eq : splitChild? row11391Orientation.signs box11391_9_gram40_run0 0 0 5 11 (-92379220116637) true = box11391_9_gram40_right := by decide +kernel

private def box11391_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_9_gram41_run0 : Option (Grid 12) := box11391_9_gram41_run0Rows.map Grid.ofRows
private theorem box11391_9_gram41_run0_eq : (box11391_9_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_9_gram41_run0 := by decide +kernel

private theorem box11391_9_gram41_run : box11391_9_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_9_gram41_run0 :=
  box11391_9_gram41_run0_eq

def box11391_9_gram41 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_9_gram41_checked : box11391_9_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram41_run (by decide +kernel)

private def box11391_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875))).map Grid.toRows)
private def box11391_9_gram42_run0 : Option (Grid 12) := box11391_9_gram42_run0Rows.map Grid.ofRows
private theorem box11391_9_gram42_run0_eq : (box11391_9_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875)) = box11391_9_gram42_run0 := by decide +kernel

private theorem box11391_9_gram42_run : box11391_9_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875) = box11391_9_gram42_run0 :=
  box11391_9_gram42_run0_eq

def box11391_9_gram42 : Tree 12 := .close 9 0x928798b698a697b587b586b582b5b8a5b875
private theorem box11391_9_gram42_checked : box11391_9_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram42_run (by decide +kernel)

def box11391_9_gram40 : Tree 12 := .split 6 0x86a5875395ba65ba53a882a5 5 11 (-92379220116637) box11391_9_gram41 box11391_9_gram42
private theorem box11391_9_gram40_checked : box11391_9_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram40_run box11391_9_gram40_left_eq box11391_9_gram40_right_eq box11391_9_gram41_checked box11391_9_gram42_checked

private def box11391_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485))).map Grid.toRows)
private def box11391_9_gram43_run0 : Option (Grid 12) := box11391_9_gram43_run0Rows.map Grid.ofRows
private theorem box11391_9_gram43_run0_eq : (box11391_9_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485)) = box11391_9_gram43_run0 := by decide +kernel

private theorem box11391_9_gram43_run : box11391_9_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485) = box11391_9_gram43_run0 :=
  box11391_9_gram43_run0_eq

def box11391_9_gram43 : Tree 12 := .close 10 0x50a9a5b8b896b87598a486a4875353a886a5a485
private theorem box11391_9_gram43_checked : box11391_9_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram43_run (by decide +kernel)

def box11391_9_gram39 : Tree 12 := .split 3 0x65b995baa5b9 5 10 (152741591864332) box11391_9_gram40 box11391_9_gram43
private theorem box11391_9_gram39_checked : box11391_9_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box11391_9_gram39_run box11391_9_gram39_left_eq box11391_9_gram39_right_eq box11391_9_gram40_checked box11391_9_gram43_checked

private def box11391_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram38_right.bind (run row11391Orientation.signs 25 0xa2b6b276b29581438172213076b997b692b63270b27682a5b295875376b953a8a2b692b6b27697b5b295765495ba65baa5b9))).map Grid.toRows)
private def box11391_9_gram44_run0 : Option (Grid 12) := box11391_9_gram44_run0Rows.map Grid.ofRows
private theorem box11391_9_gram44_run0_eq : (box11391_9_gram38_right.bind (run row11391Orientation.signs 25 0xa2b6b276b29581438172213076b997b692b63270b27682a5b295875376b953a8a2b692b6b27697b5b295765495ba65baa5b9)) = box11391_9_gram44_run0 := by decide +kernel

private theorem box11391_9_gram44_run : box11391_9_gram38_right.bind (run row11391Orientation.signs 25 0xa2b6b276b29581438172213076b997b692b63270b27682a5b295875376b953a8a2b692b6b27697b5b295765495ba65baa5b9) = box11391_9_gram44_run0 :=
  box11391_9_gram44_run0_eq

private def box11391_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram44_run0 0 0 5 10 (139864375993511) false).map Grid.toRows)
private def box11391_9_gram44_left : Option (Grid 12) := box11391_9_gram44_leftRows.map Grid.ofRows
private theorem box11391_9_gram44_left_eq : splitChild? row11391Orientation.signs box11391_9_gram44_run0 0 0 5 10 (139864375993511) false = box11391_9_gram44_left := by decide +kernel

private def box11391_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_9_gram44_run0 0 0 5 10 (139864375993511) true).map Grid.toRows)
private def box11391_9_gram44_right : Option (Grid 12) := box11391_9_gram44_rightRows.map Grid.ofRows
private theorem box11391_9_gram44_right_eq : splitChild? row11391Orientation.signs box11391_9_gram44_run0 0 0 5 10 (139864375993511) true = box11391_9_gram44_right := by decide +kernel

private def box11391_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram44_left.bind (run row11391Orientation.signs 18 0x7281218021303210218782a58143817243818271213032102187a2b6b2a582a581434381))).map Grid.toRows)
private def box11391_9_gram45_run0 : Option (Grid 12) := box11391_9_gram45_run0Rows.map Grid.ofRows
private theorem box11391_9_gram45_run0_eq : (box11391_9_gram44_left.bind (run row11391Orientation.signs 18 0x7281218021303210218782a58143817243818271213032102187a2b6b2a582a581434381)) = box11391_9_gram45_run0 := by decide +kernel

private theorem box11391_9_gram45_run : box11391_9_gram44_left.bind (run row11391Orientation.signs 18 0x7281218021303210218782a58143817243818271213032102187a2b6b2a582a581434381) = box11391_9_gram45_run0 :=
  box11391_9_gram45_run0_eq

def box11391_9_gram45 : Tree 12 := .close 18 0x7281218021303210218782a58143817243818271213032102187a2b6b2a582a581434381
private theorem box11391_9_gram45_checked : box11391_9_gram45.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box11391_9_gram45_run (by decide +kernel)

private def box11391_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_9_gram44_right.bind (run row11391Orientation.signs 8 0x7281218021303210218782a581434381))).map Grid.toRows)
private def box11391_9_gram46_run0 : Option (Grid 12) := box11391_9_gram46_run0Rows.map Grid.ofRows
private theorem box11391_9_gram46_run0_eq : (box11391_9_gram44_right.bind (run row11391Orientation.signs 8 0x7281218021303210218782a581434381)) = box11391_9_gram46_run0 := by decide +kernel

private theorem box11391_9_gram46_run : box11391_9_gram44_right.bind (run row11391Orientation.signs 8 0x7281218021303210218782a581434381) = box11391_9_gram46_run0 :=
  box11391_9_gram46_run0_eq

def box11391_9_gram46 : Tree 12 := .close 8 0x7281218021303210218782a581434381
private theorem box11391_9_gram46_checked : box11391_9_gram46.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box11391_9_gram46_run (by decide +kernel)

def box11391_9_gram44 : Tree 12 := .split 25 0xa2b6b276b29581438172213076b997b692b63270b27682a5b295875376b953a8a2b692b6b27697b5b295765495ba65baa5b9 5 10 (139864375993511) box11391_9_gram45 box11391_9_gram46
private theorem box11391_9_gram44_checked : box11391_9_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram44_run box11391_9_gram44_left_eq box11391_9_gram44_right_eq box11391_9_gram45_checked box11391_9_gram46_checked

def box11391_9_gram38 : Tree 12 := .split 0 0x0 5 11 (-69358615698396) box11391_9_gram39 box11391_9_gram44
private theorem box11391_9_gram38_checked : box11391_9_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram38_run box11391_9_gram38_left_eq box11391_9_gram38_right_eq box11391_9_gram39_checked box11391_9_gram44_checked

def box11391_9_gram30 : Tree 12 := .split 2 0x875353a8 5 11 (-115399824534878) box11391_9_gram31 box11391_9_gram38
private theorem box11391_9_gram30_checked : box11391_9_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_9_gram30_run box11391_9_gram30_left_eq box11391_9_gram30_right_eq box11391_9_gram31_checked box11391_9_gram38_checked

def box11391_9_gram0 : Tree 12 := .split 2 0xa384b372 5 10 (115399824534877) box11391_9_gram1 box11391_9_gram30
private theorem box11391_9_gram0_checked : box11391_9_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_9_start = true :=
  Tree.checkToFrom_split_eq box11391_9_gram0_run box11391_9_gram0_left_eq box11391_9_gram0_right_eq box11391_9_gram1_checked box11391_9_gram30_checked

def box11391_9 : CoherenceTree 12 := .box box11391_9_gram0

theorem box11391_9_checked : box11391_9.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11391_9_gram0)
    box11391_9_start_eq box11391_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
