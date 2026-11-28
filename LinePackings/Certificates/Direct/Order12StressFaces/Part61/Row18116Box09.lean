module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18116_9_start : Option (Grid 12) := box18116_9_startRows.map Grid.ofRows
private theorem box18116_9_start_eq : (some (angleStart row18116Pattern row18116Cuts (207112806300908, 207482242207841))) = box18116_9_start := by decide +kernel

private def box18116_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_start.bind (run row18116Orientation.signs 18 0x423121303210215354a1423021303210649774932153904374813251a341804121303210))).map Grid.toRows)
private def box18116_9_gram0_run0 : Option (Grid 12) := box18116_9_gram0_run0Rows.map Grid.ofRows
private theorem box18116_9_gram0_run0_eq : (box18116_9_start.bind (run row18116Orientation.signs 18 0x423121303210215354a1423021303210649774932153904374813251a341804121303210)) = box18116_9_gram0_run0 := by decide +kernel

private theorem box18116_9_gram0_run : box18116_9_start.bind (run row18116Orientation.signs 18 0x423121303210215354a1423021303210649774932153904374813251a341804121303210) = box18116_9_gram0_run0 :=
  box18116_9_gram0_run0_eq

private def box18116_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram0_run0 0 0 4 6 (-125335299288938) false).map Grid.toRows)
private def box18116_9_gram0_left : Option (Grid 12) := box18116_9_gram0_leftRows.map Grid.ofRows
private theorem box18116_9_gram0_left_eq : splitChild? row18116Orientation.signs box18116_9_gram0_run0 0 0 4 6 (-125335299288938) false = box18116_9_gram0_left := by decide +kernel

private def box18116_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram0_run0 0 0 4 6 (-125335299288938) true).map Grid.toRows)
private def box18116_9_gram0_right : Option (Grid 12) := box18116_9_gram0_rightRows.map Grid.ofRows
private theorem box18116_9_gram0_right_eq : splitChild? row18116Orientation.signs box18116_9_gram0_run0 0 0 4 6 (-125335299288938) true = box18116_9_gram0_right := by decide +kernel

private def box18116_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram0_left.bind (run row18116Orientation.signs 15 0x605250212130421032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box18116_9_gram1_run0 : Option (Grid 12) := box18116_9_gram1_run0Rows.map Grid.ofRows
private theorem box18116_9_gram1_run0_eq : (box18116_9_gram0_left.bind (run row18116Orientation.signs 15 0x605250212130421032102153213032102153213032102153213032102153)) = box18116_9_gram1_run0 := by decide +kernel

private theorem box18116_9_gram1_run : box18116_9_gram0_left.bind (run row18116Orientation.signs 15 0x605250212130421032102153213032102153213032102153213032102153) = box18116_9_gram1_run0 :=
  box18116_9_gram1_run0_eq

private def box18116_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram1_run0 0 0 0 6 (103976901337805) false).map Grid.toRows)
private def box18116_9_gram1_left : Option (Grid 12) := box18116_9_gram1_leftRows.map Grid.ofRows
private theorem box18116_9_gram1_left_eq : splitChild? row18116Orientation.signs box18116_9_gram1_run0 0 0 0 6 (103976901337805) false = box18116_9_gram1_left := by decide +kernel

private def box18116_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram1_run0 0 0 0 6 (103976901337805) true).map Grid.toRows)
private def box18116_9_gram1_right : Option (Grid 12) := box18116_9_gram1_rightRows.map Grid.ofRows
private theorem box18116_9_gram1_right_eq : splitChild? row18116Orientation.signs box18116_9_gram1_run0 0 0 0 6 (103976901337805) true = box18116_9_gram1_right := by decide +kernel

private theorem box18116_9_gram2_run : box18116_9_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_9_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_9_gram1_left

private def box18116_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram1_left 0 0 4 6 (-166408770748390) false).map Grid.toRows)
private def box18116_9_gram2_left : Option (Grid 12) := box18116_9_gram2_leftRows.map Grid.ofRows
private theorem box18116_9_gram2_left_eq : splitChild? row18116Orientation.signs box18116_9_gram1_left 0 0 4 6 (-166408770748390) false = box18116_9_gram2_left := by decide +kernel

private def box18116_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram1_left 0 0 4 6 (-166408770748390) true).map Grid.toRows)
private def box18116_9_gram2_right : Option (Grid 12) := box18116_9_gram2_rightRows.map Grid.ofRows
private theorem box18116_9_gram2_right_eq : splitChild? row18116Orientation.signs box18116_9_gram1_left 0 0 4 6 (-166408770748390) true = box18116_9_gram2_right := by decide +kernel

private def box18116_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864))).map Grid.toRows)
private def box18116_9_gram3_run0 : Option (Grid 12) := box18116_9_gram3_run0Rows.map Grid.ofRows
private theorem box18116_9_gram3_run0_eq : (box18116_9_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864)) = box18116_9_gram3_run0 := by decide +kernel

private theorem box18116_9_gram3_run : box18116_9_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864) = box18116_9_gram3_run0 :=
  box18116_9_gram3_run0_eq

private def box18116_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram3_run0 0 0 0 6 (63647154099859) false).map Grid.toRows)
private def box18116_9_gram3_left : Option (Grid 12) := box18116_9_gram3_leftRows.map Grid.ofRows
private theorem box18116_9_gram3_left_eq : splitChild? row18116Orientation.signs box18116_9_gram3_run0 0 0 0 6 (63647154099859) false = box18116_9_gram3_left := by decide +kernel

private def box18116_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram3_run0 0 0 0 6 (63647154099859) true).map Grid.toRows)
private def box18116_9_gram3_right : Option (Grid 12) := box18116_9_gram3_rightRows.map Grid.ofRows
private theorem box18116_9_gram3_right_eq : splitChild? row18116Orientation.signs box18116_9_gram3_run0 0 0 0 6 (63647154099859) true = box18116_9_gram3_right := by decide +kernel

private def box18116_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320))).map Grid.toRows)
private def box18116_9_gram4_run0 : Option (Grid 12) := box18116_9_gram4_run0Rows.map Grid.ofRows
private theorem box18116_9_gram4_run0_eq : (box18116_9_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320)) = box18116_9_gram4_run0 := by decide +kernel

private theorem box18116_9_gram4_run : box18116_9_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320) = box18116_9_gram4_run0 :=
  box18116_9_gram4_run0_eq

def box18116_9_gram4 : Tree 12 := .close 5 0x90649063634161306320
private theorem box18116_9_gram4_checked : box18116_9_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_9_gram4_run (by decide +kernel)

private theorem box18116_9_gram5_run : box18116_9_gram3_right.bind (run row18116Orientation.signs 0 0x0) = box18116_9_gram3_right :=
  run_from_zero row18116Orientation.signs 0 box18116_9_gram3_right

private def box18116_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram3_right 0 0 4 6 (-186945506478116) false).map Grid.toRows)
private def box18116_9_gram5_left : Option (Grid 12) := box18116_9_gram5_leftRows.map Grid.ofRows
private theorem box18116_9_gram5_left_eq : splitChild? row18116Orientation.signs box18116_9_gram3_right 0 0 4 6 (-186945506478116) false = box18116_9_gram5_left := by decide +kernel

private def box18116_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram3_right 0 0 4 6 (-186945506478116) true).map Grid.toRows)
private def box18116_9_gram5_right : Option (Grid 12) := box18116_9_gram5_rightRows.map Grid.ofRows
private theorem box18116_9_gram5_right_eq : splitChild? row18116Orientation.signs box18116_9_gram3_right 0 0 4 6 (-186945506478116) true = box18116_9_gram5_right := by decide +kernel

private def box18116_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_9_gram6_run0 : Option (Grid 12) := box18116_9_gram6_run0Rows.map Grid.ofRows
private theorem box18116_9_gram6_run0_eq : (box18116_9_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_9_gram6_run0 := by decide +kernel

private theorem box18116_9_gram6_run : box18116_9_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_9_gram6_run0 :=
  box18116_9_gram6_run0_eq

def box18116_9_gram6 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_9_gram6_checked : box18116_9_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_9_gram6_run (by decide +kernel)

private def box18116_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064))).map Grid.toRows)
private def box18116_9_gram7_run0 : Option (Grid 12) := box18116_9_gram7_run0Rows.map Grid.ofRows
private theorem box18116_9_gram7_run0_eq : (box18116_9_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064)) = box18116_9_gram7_run0 := by decide +kernel

private theorem box18116_9_gram7_run : box18116_9_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064) = box18116_9_gram7_run0 :=
  box18116_9_gram7_run0_eq

def box18116_9_gram7 : Tree 12 := .close 4 0x9084986490648064
private theorem box18116_9_gram7_checked : box18116_9_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram7_run (by decide +kernel)

def box18116_9_gram5 : Tree 12 := .split 0 0x0 4 6 (-186945506478116) box18116_9_gram6 box18116_9_gram7
private theorem box18116_9_gram5_checked : box18116_9_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box18116_9_gram5_run box18116_9_gram5_left_eq box18116_9_gram5_right_eq box18116_9_gram6_checked box18116_9_gram7_checked

def box18116_9_gram3 : Tree 12 := .split 5 0x63848394619491849864 0 6 (63647154099859) box18116_9_gram4 box18116_9_gram5
private theorem box18116_9_gram3_checked : box18116_9_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_9_gram3_run box18116_9_gram3_left_eq box18116_9_gram3_right_eq box18116_9_gram4_checked box18116_9_gram5_checked

private def box18116_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_9_gram8_run0 : Option (Grid 12) := box18116_9_gram8_run0Rows.map Grid.ofRows
private theorem box18116_9_gram8_run0_eq : (box18116_9_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_9_gram8_run0 := by decide +kernel

private theorem box18116_9_gram8_run : box18116_9_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_9_gram8_run0 :=
  box18116_9_gram8_run0_eq

def box18116_9_gram8 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_9_gram8_checked : box18116_9_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram8_run (by decide +kernel)

def box18116_9_gram2 : Tree 12 := .split 0 0x0 4 6 (-166408770748390) box18116_9_gram3 box18116_9_gram8
private theorem box18116_9_gram2_checked : box18116_9_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_9_gram2_run box18116_9_gram2_left_eq box18116_9_gram2_right_eq box18116_9_gram3_checked box18116_9_gram8_checked

private def box18116_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram1_right.bind (run row18116Orientation.signs 1 0x6320))).map Grid.toRows)
private def box18116_9_gram9_run0 : Option (Grid 12) := box18116_9_gram9_run0Rows.map Grid.ofRows
private theorem box18116_9_gram9_run0_eq : (box18116_9_gram1_right.bind (run row18116Orientation.signs 1 0x6320)) = box18116_9_gram9_run0 := by decide +kernel

private theorem box18116_9_gram9_run : box18116_9_gram1_right.bind (run row18116Orientation.signs 1 0x6320) = box18116_9_gram9_run0 :=
  box18116_9_gram9_run0_eq

private def box18116_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram9_run0 0 0 4 6 (-166408770748390) false).map Grid.toRows)
private def box18116_9_gram9_left : Option (Grid 12) := box18116_9_gram9_leftRows.map Grid.ofRows
private theorem box18116_9_gram9_left_eq : splitChild? row18116Orientation.signs box18116_9_gram9_run0 0 0 4 6 (-166408770748390) false = box18116_9_gram9_left := by decide +kernel

private def box18116_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram9_run0 0 0 4 6 (-166408770748390) true).map Grid.toRows)
private def box18116_9_gram9_right : Option (Grid 12) := box18116_9_gram9_rightRows.map Grid.ofRows
private theorem box18116_9_gram9_right_eq : splitChild? row18116Orientation.signs box18116_9_gram9_run0 0 0 4 6 (-166408770748390) true = box18116_9_gram9_right := by decide +kernel

private theorem box18116_9_gram10_run : box18116_9_gram9_left.bind (run row18116Orientation.signs 0 0x0) = box18116_9_gram9_left :=
  run_from_zero row18116Orientation.signs 0 box18116_9_gram9_left

private def box18116_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram9_left 0 0 0 6 (144306648575751) false).map Grid.toRows)
private def box18116_9_gram10_left : Option (Grid 12) := box18116_9_gram10_leftRows.map Grid.ofRows
private theorem box18116_9_gram10_left_eq : splitChild? row18116Orientation.signs box18116_9_gram9_left 0 0 0 6 (144306648575751) false = box18116_9_gram10_left := by decide +kernel

private def box18116_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram9_left 0 0 0 6 (144306648575751) true).map Grid.toRows)
private def box18116_9_gram10_right : Option (Grid 12) := box18116_9_gram10_rightRows.map Grid.ofRows
private theorem box18116_9_gram10_right_eq : splitChild? row18116Orientation.signs box18116_9_gram9_left 0 0 0 6 (144306648575751) true = box18116_9_gram10_right := by decide +kernel

private def box18116_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram10_left.bind (run row18116Orientation.signs 5 0x42868276926372636340))).map Grid.toRows)
private def box18116_9_gram11_run0 : Option (Grid 12) := box18116_9_gram11_run0Rows.map Grid.ofRows
private theorem box18116_9_gram11_run0_eq : (box18116_9_gram10_left.bind (run row18116Orientation.signs 5 0x42868276926372636340)) = box18116_9_gram11_run0 := by decide +kernel

private theorem box18116_9_gram11_run : box18116_9_gram10_left.bind (run row18116Orientation.signs 5 0x42868276926372636340) = box18116_9_gram11_run0 :=
  box18116_9_gram11_run0_eq

private def box18116_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram11_run0 0 0 4 6 (-186945506478116) false).map Grid.toRows)
private def box18116_9_gram11_left : Option (Grid 12) := box18116_9_gram11_leftRows.map Grid.ofRows
private theorem box18116_9_gram11_left_eq : splitChild? row18116Orientation.signs box18116_9_gram11_run0 0 0 4 6 (-186945506478116) false = box18116_9_gram11_left := by decide +kernel

private def box18116_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram11_run0 0 0 4 6 (-186945506478116) true).map Grid.toRows)
private def box18116_9_gram11_right : Option (Grid 12) := box18116_9_gram11_rightRows.map Grid.ofRows
private theorem box18116_9_gram11_right_eq : splitChild? row18116Orientation.signs box18116_9_gram11_run0 0 0 4 6 (-186945506478116) true = box18116_9_gram11_right := by decide +kernel

private def box18116_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram11_left.bind (run row18116Orientation.signs 10 0x2140213042868243214332404286829383949864))).map Grid.toRows)
private def box18116_9_gram12_run0 : Option (Grid 12) := box18116_9_gram12_run0Rows.map Grid.ofRows
private theorem box18116_9_gram12_run0_eq : (box18116_9_gram11_left.bind (run row18116Orientation.signs 10 0x2140213042868243214332404286829383949864)) = box18116_9_gram12_run0 := by decide +kernel

private theorem box18116_9_gram12_run : box18116_9_gram11_left.bind (run row18116Orientation.signs 10 0x2140213042868243214332404286829383949864) = box18116_9_gram12_run0 :=
  box18116_9_gram12_run0_eq

def box18116_9_gram12 : Tree 12 := .close 10 0x2140213042868243214332404286829383949864
private theorem box18116_9_gram12_checked : box18116_9_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box18116_9_gram12_run (by decide +kernel)

private def box18116_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram11_right.bind (run row18116Orientation.signs 4 0x2140428682949864))).map Grid.toRows)
private def box18116_9_gram13_run0 : Option (Grid 12) := box18116_9_gram13_run0Rows.map Grid.ofRows
private theorem box18116_9_gram13_run0_eq : (box18116_9_gram11_right.bind (run row18116Orientation.signs 4 0x2140428682949864)) = box18116_9_gram13_run0 := by decide +kernel

private theorem box18116_9_gram13_run : box18116_9_gram11_right.bind (run row18116Orientation.signs 4 0x2140428682949864) = box18116_9_gram13_run0 :=
  box18116_9_gram13_run0_eq

def box18116_9_gram13 : Tree 12 := .close 4 0x2140428682949864
private theorem box18116_9_gram13_checked : box18116_9_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram13_run (by decide +kernel)

def box18116_9_gram11 : Tree 12 := .split 5 0x42868276926372636340 4 6 (-186945506478116) box18116_9_gram12 box18116_9_gram13
private theorem box18116_9_gram11_checked : box18116_9_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box18116_9_gram11_run box18116_9_gram11_left_eq box18116_9_gram11_right_eq box18116_9_gram12_checked box18116_9_gram13_checked

private def box18116_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram10_right.bind (run row18116Orientation.signs 27 0xa05454a3a473a453a043a352a0523240541053104210a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320))).map Grid.toRows)
private def box18116_9_gram14_run0 : Option (Grid 12) := box18116_9_gram14_run0Rows.map Grid.ofRows
private theorem box18116_9_gram14_run0_eq : (box18116_9_gram10_right.bind (run row18116Orientation.signs 27 0xa05454a3a473a453a043a352a0523240541053104210a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320)) = box18116_9_gram14_run0 := by decide +kernel

private theorem box18116_9_gram14_run : box18116_9_gram10_right.bind (run row18116Orientation.signs 27 0xa05454a3a473a453a043a352a0523240541053104210a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320) = box18116_9_gram14_run0 :=
  box18116_9_gram14_run0_eq

def box18116_9_gram14 : Tree 12 := .close 27 0xa05454a3a473a453a043a352a0523240541053104210a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320
private theorem box18116_9_gram14_checked : box18116_9_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram14_run (by decide +kernel)

def box18116_9_gram10 : Tree 12 := .split 0 0x0 0 6 (144306648575751) box18116_9_gram11 box18116_9_gram14
private theorem box18116_9_gram10_checked : box18116_9_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_9_gram10_run box18116_9_gram10_left_eq box18116_9_gram10_right_eq box18116_9_gram11_checked box18116_9_gram14_checked

private def box18116_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram9_right.bind (run row18116Orientation.signs 1 0x9864))).map Grid.toRows)
private def box18116_9_gram15_run0 : Option (Grid 12) := box18116_9_gram15_run0Rows.map Grid.ofRows
private theorem box18116_9_gram15_run0_eq : (box18116_9_gram9_right.bind (run row18116Orientation.signs 1 0x9864)) = box18116_9_gram15_run0 := by decide +kernel

private theorem box18116_9_gram15_run : box18116_9_gram9_right.bind (run row18116Orientation.signs 1 0x9864) = box18116_9_gram15_run0 :=
  box18116_9_gram15_run0_eq

private def box18116_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram15_run0 0 0 0 6 (144306648575751) false).map Grid.toRows)
private def box18116_9_gram15_left : Option (Grid 12) := box18116_9_gram15_leftRows.map Grid.ofRows
private theorem box18116_9_gram15_left_eq : splitChild? row18116Orientation.signs box18116_9_gram15_run0 0 0 0 6 (144306648575751) false = box18116_9_gram15_left := by decide +kernel

private def box18116_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram15_run0 0 0 0 6 (144306648575751) true).map Grid.toRows)
private def box18116_9_gram15_right : Option (Grid 12) := box18116_9_gram15_rightRows.map Grid.ofRows
private theorem box18116_9_gram15_right_eq : splitChild? row18116Orientation.signs box18116_9_gram15_run0 0 0 0 6 (144306648575751) true = box18116_9_gram15_right := by decide +kernel

private def box18116_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram15_left.bind (run row18116Orientation.signs 14 0x42104286218682946194926461526532913232404296926342606340))).map Grid.toRows)
private def box18116_9_gram16_run0 : Option (Grid 12) := box18116_9_gram16_run0Rows.map Grid.ofRows
private theorem box18116_9_gram16_run0_eq : (box18116_9_gram15_left.bind (run row18116Orientation.signs 14 0x42104286218682946194926461526532913232404296926342606340)) = box18116_9_gram16_run0 := by decide +kernel

private theorem box18116_9_gram16_run : box18116_9_gram15_left.bind (run row18116Orientation.signs 14 0x42104286218682946194926461526532913232404296926342606340) = box18116_9_gram16_run0 :=
  box18116_9_gram16_run0_eq

def box18116_9_gram16 : Tree 12 := .close 14 0x42104286218682946194926461526532913232404296926342606340
private theorem box18116_9_gram16_checked : box18116_9_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box18116_9_gram16_run (by decide +kernel)

private def box18116_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram15_right.bind (run row18116Orientation.signs 17 0x42104286218682946194926363974286918682769763726361526532634061406320))).map Grid.toRows)
private def box18116_9_gram17_run0 : Option (Grid 12) := box18116_9_gram17_run0Rows.map Grid.ofRows
private theorem box18116_9_gram17_run0_eq : (box18116_9_gram15_right.bind (run row18116Orientation.signs 17 0x42104286218682946194926363974286918682769763726361526532634061406320)) = box18116_9_gram17_run0 := by decide +kernel

private theorem box18116_9_gram17_run : box18116_9_gram15_right.bind (run row18116Orientation.signs 17 0x42104286218682946194926363974286918682769763726361526532634061406320) = box18116_9_gram17_run0 :=
  box18116_9_gram17_run0_eq

def box18116_9_gram17 : Tree 12 := .close 17 0x42104286218682946194926363974286918682769763726361526532634061406320
private theorem box18116_9_gram17_checked : box18116_9_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram17_run (by decide +kernel)

def box18116_9_gram15 : Tree 12 := .split 1 0x9864 0 6 (144306648575751) box18116_9_gram16 box18116_9_gram17
private theorem box18116_9_gram15_checked : box18116_9_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box18116_9_gram15_run box18116_9_gram15_left_eq box18116_9_gram15_right_eq box18116_9_gram16_checked box18116_9_gram17_checked

def box18116_9_gram9 : Tree 12 := .split 1 0x6320 4 6 (-166408770748390) box18116_9_gram10 box18116_9_gram15
private theorem box18116_9_gram9_checked : box18116_9_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_9_gram9_run box18116_9_gram9_left_eq box18116_9_gram9_right_eq box18116_9_gram10_checked box18116_9_gram15_checked

def box18116_9_gram1 : Tree 12 := .split 15 0x605250212130421032102153213032102153213032102153213032102153 0 6 (103976901337805) box18116_9_gram2 box18116_9_gram9
private theorem box18116_9_gram1_checked : box18116_9_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_9_gram1_run box18116_9_gram1_left_eq box18116_9_gram1_right_eq box18116_9_gram2_checked box18116_9_gram9_checked

private def box18116_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram0_right.bind (run row18116Orientation.signs 26 0x605250212130321060a42153a051a041213032106397a187a764a154215397812130541032107496a69463946184986421535021))).map Grid.toRows)
private def box18116_9_gram18_run0 : Option (Grid 12) := box18116_9_gram18_run0Rows.map Grid.ofRows
private theorem box18116_9_gram18_run0_eq : (box18116_9_gram0_right.bind (run row18116Orientation.signs 26 0x605250212130321060a42153a051a041213032106397a187a764a154215397812130541032107496a69463946184986421535021)) = box18116_9_gram18_run0 := by decide +kernel

private theorem box18116_9_gram18_run : box18116_9_gram0_right.bind (run row18116Orientation.signs 26 0x605250212130321060a42153a051a041213032106397a187a764a154215397812130541032107496a69463946184986421535021) = box18116_9_gram18_run0 :=
  box18116_9_gram18_run0_eq

private def box18116_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram18_run0 0 0 0 6 (123521001923201) false).map Grid.toRows)
private def box18116_9_gram18_left : Option (Grid 12) := box18116_9_gram18_leftRows.map Grid.ofRows
private theorem box18116_9_gram18_left_eq : splitChild? row18116Orientation.signs box18116_9_gram18_run0 0 0 0 6 (123521001923201) false = box18116_9_gram18_left := by decide +kernel

private def box18116_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_9_gram18_run0 0 0 0 6 (123521001923201) true).map Grid.toRows)
private def box18116_9_gram18_right : Option (Grid 12) := box18116_9_gram18_rightRows.map Grid.ofRows
private theorem box18116_9_gram18_right_eq : splitChild? row18116Orientation.signs box18116_9_gram18_run0 0 0 0 6 (123521001923201) true = box18116_9_gram18_right := by decide +kernel

private def box18116_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120))).map Grid.toRows)
private def box18116_9_gram19_run0 : Option (Grid 12) := box18116_9_gram19_run0Rows.map Grid.ofRows
private theorem box18116_9_gram19_run0_eq : (box18116_9_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120)) = box18116_9_gram19_run0 := by decide +kernel

private theorem box18116_9_gram19_run : box18116_9_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120) = box18116_9_gram19_run0 :=
  box18116_9_gram19_run0_eq

def box18116_9_gram19 : Tree 12 := .close 5 0x65326341654061406120
private theorem box18116_9_gram19_checked : box18116_9_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box18116_9_gram19_run (by decide +kernel)

private def box18116_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_9_gram18_right.bind (run row18116Orientation.signs 12 0x605260425041423154606540541042969263506265326320))).map Grid.toRows)
private def box18116_9_gram20_run0 : Option (Grid 12) := box18116_9_gram20_run0Rows.map Grid.ofRows
private theorem box18116_9_gram20_run0_eq : (box18116_9_gram18_right.bind (run row18116Orientation.signs 12 0x605260425041423154606540541042969263506265326320)) = box18116_9_gram20_run0 := by decide +kernel

private theorem box18116_9_gram20_run : box18116_9_gram18_right.bind (run row18116Orientation.signs 12 0x605260425041423154606540541042969263506265326320) = box18116_9_gram20_run0 :=
  box18116_9_gram20_run0_eq

def box18116_9_gram20 : Tree 12 := .close 12 0x605260425041423154606540541042969263506265326320
private theorem box18116_9_gram20_checked : box18116_9_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box18116_9_gram20_run (by decide +kernel)

def box18116_9_gram18 : Tree 12 := .split 26 0x605250212130321060a42153a051a041213032106397a187a764a154215397812130541032107496a69463946184986421535021 0 6 (123521001923201) box18116_9_gram19 box18116_9_gram20
private theorem box18116_9_gram18_checked : box18116_9_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_9_gram18_run box18116_9_gram18_left_eq box18116_9_gram18_right_eq box18116_9_gram19_checked box18116_9_gram20_checked

def box18116_9_gram0 : Tree 12 := .split 18 0x423121303210215354a1423021303210649774932153904374813251a341804121303210 4 6 (-125335299288938) box18116_9_gram1 box18116_9_gram18
private theorem box18116_9_gram0_checked : box18116_9_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_9_start = true :=
  Tree.checkToFrom_split_eq box18116_9_gram0_run box18116_9_gram0_left_eq box18116_9_gram0_right_eq box18116_9_gram1_checked box18116_9_gram18_checked

def box18116_9 : CoherenceTree 12 := .box box18116_9_gram0

theorem box18116_9_checked : box18116_9.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18116_9_gram0)
    box18116_9_start_eq box18116_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
