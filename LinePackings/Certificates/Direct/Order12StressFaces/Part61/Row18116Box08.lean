module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18116_8_start : Option (Grid 12) := box18116_8_startRows.map Grid.ofRows
private theorem box18116_8_start_eq : (some (angleStart row18116Pattern row18116Cuts (206743370393976, 207112806300908))) = box18116_8_start := by decide +kernel

private def box18116_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_start.bind (run row18116Orientation.signs 15 0x423121303210215342302130321064972153904354a17481804121303210))).map Grid.toRows)
private def box18116_8_gram0_run0 : Option (Grid 12) := box18116_8_gram0_run0Rows.map Grid.ofRows
private theorem box18116_8_gram0_run0_eq : (box18116_8_start.bind (run row18116Orientation.signs 15 0x423121303210215342302130321064972153904354a17481804121303210)) = box18116_8_gram0_run0 := by decide +kernel

private theorem box18116_8_gram0_run : box18116_8_start.bind (run row18116Orientation.signs 15 0x423121303210215342302130321064972153904354a17481804121303210) = box18116_8_gram0_run0 :=
  box18116_8_gram0_run0_eq

private def box18116_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram0_run0 0 0 4 6 (-123950781345937) false).map Grid.toRows)
private def box18116_8_gram0_left : Option (Grid 12) := box18116_8_gram0_leftRows.map Grid.ofRows
private theorem box18116_8_gram0_left_eq : splitChild? row18116Orientation.signs box18116_8_gram0_run0 0 0 4 6 (-123950781345937) false = box18116_8_gram0_left := by decide +kernel

private def box18116_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram0_run0 0 0 4 6 (-123950781345937) true).map Grid.toRows)
private def box18116_8_gram0_right : Option (Grid 12) := box18116_8_gram0_rightRows.map Grid.ofRows
private theorem box18116_8_gram0_right_eq : splitChild? row18116Orientation.signs box18116_8_gram0_run0 0 0 4 6 (-123950781345937) true = box18116_8_gram0_right := by decide +kernel

private def box18116_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram0_left.bind (run row18116Orientation.signs 14 0x42105021213032102153321021536052502121303210215321303210))).map Grid.toRows)
private def box18116_8_gram1_run0 : Option (Grid 12) := box18116_8_gram1_run0Rows.map Grid.ofRows
private theorem box18116_8_gram1_run0_eq : (box18116_8_gram0_left.bind (run row18116Orientation.signs 14 0x42105021213032102153321021536052502121303210215321303210)) = box18116_8_gram1_run0 := by decide +kernel

private theorem box18116_8_gram1_run : box18116_8_gram0_left.bind (run row18116Orientation.signs 14 0x42105021213032102153321021536052502121303210215321303210) = box18116_8_gram1_run0 :=
  box18116_8_gram1_run0_eq

private def box18116_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram1_run0 0 0 0 6 (103087680463190) false).map Grid.toRows)
private def box18116_8_gram1_left : Option (Grid 12) := box18116_8_gram1_leftRows.map Grid.ofRows
private theorem box18116_8_gram1_left_eq : splitChild? row18116Orientation.signs box18116_8_gram1_run0 0 0 0 6 (103087680463190) false = box18116_8_gram1_left := by decide +kernel

private def box18116_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram1_run0 0 0 0 6 (103087680463190) true).map Grid.toRows)
private def box18116_8_gram1_right : Option (Grid 12) := box18116_8_gram1_rightRows.map Grid.ofRows
private theorem box18116_8_gram1_right_eq : splitChild? row18116Orientation.signs box18116_8_gram1_run0 0 0 0 6 (103087680463190) true = box18116_8_gram1_right := by decide +kernel

private theorem box18116_8_gram2_run : box18116_8_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_8_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_8_gram1_left

private def box18116_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram1_left 0 0 4 6 (-165531793823423) false).map Grid.toRows)
private def box18116_8_gram2_left : Option (Grid 12) := box18116_8_gram2_leftRows.map Grid.ofRows
private theorem box18116_8_gram2_left_eq : splitChild? row18116Orientation.signs box18116_8_gram1_left 0 0 4 6 (-165531793823423) false = box18116_8_gram2_left := by decide +kernel

private def box18116_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram1_left 0 0 4 6 (-165531793823423) true).map Grid.toRows)
private def box18116_8_gram2_right : Option (Grid 12) := box18116_8_gram2_rightRows.map Grid.ofRows
private theorem box18116_8_gram2_right_eq : splitChild? row18116Orientation.signs box18116_8_gram1_left 0 0 4 6 (-165531793823423) true = box18116_8_gram2_right := by decide +kernel

private def box18116_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864))).map Grid.toRows)
private def box18116_8_gram3_run0 : Option (Grid 12) := box18116_8_gram3_run0Rows.map Grid.ofRows
private theorem box18116_8_gram3_run0_eq : (box18116_8_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864)) = box18116_8_gram3_run0 := by decide +kernel

private theorem box18116_8_gram3_run : box18116_8_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864) = box18116_8_gram3_run0 :=
  box18116_8_gram3_run0_eq

private def box18116_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram3_run0 0 0 0 6 (62659357430641) false).map Grid.toRows)
private def box18116_8_gram3_left : Option (Grid 12) := box18116_8_gram3_leftRows.map Grid.ofRows
private theorem box18116_8_gram3_left_eq : splitChild? row18116Orientation.signs box18116_8_gram3_run0 0 0 0 6 (62659357430641) false = box18116_8_gram3_left := by decide +kernel

private def box18116_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram3_run0 0 0 0 6 (62659357430641) true).map Grid.toRows)
private def box18116_8_gram3_right : Option (Grid 12) := box18116_8_gram3_rightRows.map Grid.ofRows
private theorem box18116_8_gram3_right_eq : splitChild? row18116Orientation.signs box18116_8_gram3_run0 0 0 0 6 (62659357430641) true = box18116_8_gram3_right := by decide +kernel

private def box18116_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320))).map Grid.toRows)
private def box18116_8_gram4_run0 : Option (Grid 12) := box18116_8_gram4_run0Rows.map Grid.ofRows
private theorem box18116_8_gram4_run0_eq : (box18116_8_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320)) = box18116_8_gram4_run0 := by decide +kernel

private theorem box18116_8_gram4_run : box18116_8_gram3_left.bind (run row18116Orientation.signs 5 0x90649063634161306320) = box18116_8_gram4_run0 :=
  box18116_8_gram4_run0_eq

def box18116_8_gram4 : Tree 12 := .close 5 0x90649063634161306320
private theorem box18116_8_gram4_checked : box18116_8_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_8_gram4_run (by decide +kernel)

private theorem box18116_8_gram5_run : box18116_8_gram3_right.bind (run row18116Orientation.signs 0 0x0) = box18116_8_gram3_right :=
  run_from_zero row18116Orientation.signs 0 box18116_8_gram3_right

private def box18116_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram3_right 0 0 4 6 (-186322300062166) false).map Grid.toRows)
private def box18116_8_gram5_left : Option (Grid 12) := box18116_8_gram5_leftRows.map Grid.ofRows
private theorem box18116_8_gram5_left_eq : splitChild? row18116Orientation.signs box18116_8_gram3_right 0 0 4 6 (-186322300062166) false = box18116_8_gram5_left := by decide +kernel

private def box18116_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram3_right 0 0 4 6 (-186322300062166) true).map Grid.toRows)
private def box18116_8_gram5_right : Option (Grid 12) := box18116_8_gram5_rightRows.map Grid.ofRows
private theorem box18116_8_gram5_right_eq : splitChild? row18116Orientation.signs box18116_8_gram3_right 0 0 4 6 (-186322300062166) true = box18116_8_gram5_right := by decide +kernel

private def box18116_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_8_gram6_run0 : Option (Grid 12) := box18116_8_gram6_run0Rows.map Grid.ofRows
private theorem box18116_8_gram6_run0_eq : (box18116_8_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_8_gram6_run0 := by decide +kernel

private theorem box18116_8_gram6_run : box18116_8_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_8_gram6_run0 :=
  box18116_8_gram6_run0_eq

def box18116_8_gram6 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_8_gram6_checked : box18116_8_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_8_gram6_run (by decide +kernel)

private def box18116_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064))).map Grid.toRows)
private def box18116_8_gram7_run0 : Option (Grid 12) := box18116_8_gram7_run0Rows.map Grid.ofRows
private theorem box18116_8_gram7_run0_eq : (box18116_8_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064)) = box18116_8_gram7_run0 := by decide +kernel

private theorem box18116_8_gram7_run : box18116_8_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064) = box18116_8_gram7_run0 :=
  box18116_8_gram7_run0_eq

def box18116_8_gram7 : Tree 12 := .close 4 0x9084986490648064
private theorem box18116_8_gram7_checked : box18116_8_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram7_run (by decide +kernel)

def box18116_8_gram5 : Tree 12 := .split 0 0x0 4 6 (-186322300062166) box18116_8_gram6 box18116_8_gram7
private theorem box18116_8_gram5_checked : box18116_8_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box18116_8_gram5_run box18116_8_gram5_left_eq box18116_8_gram5_right_eq box18116_8_gram6_checked box18116_8_gram7_checked

def box18116_8_gram3 : Tree 12 := .split 5 0x63848394619491849864 0 6 (62659357430641) box18116_8_gram4 box18116_8_gram5
private theorem box18116_8_gram3_checked : box18116_8_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_8_gram3_run box18116_8_gram3_left_eq box18116_8_gram3_right_eq box18116_8_gram4_checked box18116_8_gram5_checked

private def box18116_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_8_gram8_run0 : Option (Grid 12) := box18116_8_gram8_run0Rows.map Grid.ofRows
private theorem box18116_8_gram8_run0_eq : (box18116_8_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_8_gram8_run0 := by decide +kernel

private theorem box18116_8_gram8_run : box18116_8_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_8_gram8_run0 :=
  box18116_8_gram8_run0_eq

def box18116_8_gram8 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_8_gram8_checked : box18116_8_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram8_run (by decide +kernel)

def box18116_8_gram2 : Tree 12 := .split 0 0x0 4 6 (-165531793823423) box18116_8_gram3 box18116_8_gram8
private theorem box18116_8_gram2_checked : box18116_8_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_8_gram2_run box18116_8_gram2_left_eq box18116_8_gram2_right_eq box18116_8_gram3_checked box18116_8_gram8_checked

private def box18116_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram1_right.bind (run row18116Orientation.signs 2 0xa3416320))).map Grid.toRows)
private def box18116_8_gram9_run0 : Option (Grid 12) := box18116_8_gram9_run0Rows.map Grid.ofRows
private theorem box18116_8_gram9_run0_eq : (box18116_8_gram1_right.bind (run row18116Orientation.signs 2 0xa3416320)) = box18116_8_gram9_run0 := by decide +kernel

private theorem box18116_8_gram9_run : box18116_8_gram1_right.bind (run row18116Orientation.signs 2 0xa3416320) = box18116_8_gram9_run0 :=
  box18116_8_gram9_run0_eq

private def box18116_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram9_run0 0 0 4 6 (-165531793823423) false).map Grid.toRows)
private def box18116_8_gram9_left : Option (Grid 12) := box18116_8_gram9_leftRows.map Grid.ofRows
private theorem box18116_8_gram9_left_eq : splitChild? row18116Orientation.signs box18116_8_gram9_run0 0 0 4 6 (-165531793823423) false = box18116_8_gram9_left := by decide +kernel

private def box18116_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram9_run0 0 0 4 6 (-165531793823423) true).map Grid.toRows)
private def box18116_8_gram9_right : Option (Grid 12) := box18116_8_gram9_rightRows.map Grid.ofRows
private theorem box18116_8_gram9_right_eq : splitChild? row18116Orientation.signs box18116_8_gram9_run0 0 0 4 6 (-165531793823423) true = box18116_8_gram9_right := by decide +kernel

private def box18116_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram9_left.bind (run row18116Orientation.signs 4 0x6194913292636394))).map Grid.toRows)
private def box18116_8_gram10_run0 : Option (Grid 12) := box18116_8_gram10_run0Rows.map Grid.ofRows
private theorem box18116_8_gram10_run0_eq : (box18116_8_gram9_left.bind (run row18116Orientation.signs 4 0x6194913292636394)) = box18116_8_gram10_run0 := by decide +kernel

private theorem box18116_8_gram10_run : box18116_8_gram9_left.bind (run row18116Orientation.signs 4 0x6194913292636394) = box18116_8_gram10_run0 :=
  box18116_8_gram10_run0_eq

private def box18116_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram10_run0 0 0 0 6 (143516003495739) false).map Grid.toRows)
private def box18116_8_gram10_left : Option (Grid 12) := box18116_8_gram10_leftRows.map Grid.ofRows
private theorem box18116_8_gram10_left_eq : splitChild? row18116Orientation.signs box18116_8_gram10_run0 0 0 0 6 (143516003495739) false = box18116_8_gram10_left := by decide +kernel

private def box18116_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram10_run0 0 0 0 6 (143516003495739) true).map Grid.toRows)
private def box18116_8_gram10_right : Option (Grid 12) := box18116_8_gram10_rightRows.map Grid.ofRows
private theorem box18116_8_gram10_right_eq : splitChild? row18116Orientation.signs box18116_8_gram10_run0 0 0 0 6 (143516003495739) true = box18116_8_gram10_right := by decide +kernel

private def box18116_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram10_left.bind (run row18116Orientation.signs 8 0x91324286827692637263768163406120))).map Grid.toRows)
private def box18116_8_gram11_run0 : Option (Grid 12) := box18116_8_gram11_run0Rows.map Grid.ofRows
private theorem box18116_8_gram11_run0_eq : (box18116_8_gram10_left.bind (run row18116Orientation.signs 8 0x91324286827692637263768163406120)) = box18116_8_gram11_run0 := by decide +kernel

private theorem box18116_8_gram11_run : box18116_8_gram10_left.bind (run row18116Orientation.signs 8 0x91324286827692637263768163406120) = box18116_8_gram11_run0 :=
  box18116_8_gram11_run0_eq

private def box18116_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram11_run0 0 0 4 6 (-186322300062166) false).map Grid.toRows)
private def box18116_8_gram11_left : Option (Grid 12) := box18116_8_gram11_leftRows.map Grid.ofRows
private theorem box18116_8_gram11_left_eq : splitChild? row18116Orientation.signs box18116_8_gram11_run0 0 0 4 6 (-186322300062166) false = box18116_8_gram11_left := by decide +kernel

private def box18116_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram11_run0 0 0 4 6 (-186322300062166) true).map Grid.toRows)
private def box18116_8_gram11_right : Option (Grid 12) := box18116_8_gram11_rightRows.map Grid.ofRows
private theorem box18116_8_gram11_right_eq : splitChild? row18116Orientation.signs box18116_8_gram11_run0 0 0 4 6 (-186322300062166) true = box18116_8_gram11_right := by decide +kernel

private def box18116_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram11_left.bind (run row18116Orientation.signs 18 0x214021303210428621868293926361526532324042868276839463946194986472636340))).map Grid.toRows)
private def box18116_8_gram12_run0 : Option (Grid 12) := box18116_8_gram12_run0Rows.map Grid.ofRows
private theorem box18116_8_gram12_run0_eq : (box18116_8_gram11_left.bind (run row18116Orientation.signs 18 0x214021303210428621868293926361526532324042868276839463946194986472636340)) = box18116_8_gram12_run0 := by decide +kernel

private theorem box18116_8_gram12_run : box18116_8_gram11_left.bind (run row18116Orientation.signs 18 0x214021303210428621868293926361526532324042868276839463946194986472636340) = box18116_8_gram12_run0 :=
  box18116_8_gram12_run0_eq

def box18116_8_gram12 : Tree 12 := .close 18 0x214021303210428621868293926361526532324042868276839463946194986472636340
private theorem box18116_8_gram12_checked : box18116_8_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box18116_8_gram12_run (by decide +kernel)

private def box18116_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram11_right.bind (run row18116Orientation.signs 6 0x421042862186829461949864))).map Grid.toRows)
private def box18116_8_gram13_run0 : Option (Grid 12) := box18116_8_gram13_run0Rows.map Grid.ofRows
private theorem box18116_8_gram13_run0_eq : (box18116_8_gram11_right.bind (run row18116Orientation.signs 6 0x421042862186829461949864)) = box18116_8_gram13_run0 := by decide +kernel

private theorem box18116_8_gram13_run : box18116_8_gram11_right.bind (run row18116Orientation.signs 6 0x421042862186829461949864) = box18116_8_gram13_run0 :=
  box18116_8_gram13_run0_eq

def box18116_8_gram13 : Tree 12 := .close 6 0x421042862186829461949864
private theorem box18116_8_gram13_checked : box18116_8_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram13_run (by decide +kernel)

def box18116_8_gram11 : Tree 12 := .split 8 0x91324286827692637263768163406120 4 6 (-186322300062166) box18116_8_gram12 box18116_8_gram13
private theorem box18116_8_gram11_checked : box18116_8_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box18116_8_gram11_run box18116_8_gram11_left_eq box18116_8_gram11_right_eq box18116_8_gram12_checked box18116_8_gram13_checked

private def box18116_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram10_right.bind (run row18116Orientation.signs 27 0xa364a654a35454a3a473a6536453a3526532324054105310a3b7b3974286b3768276a265a7b4b6939763746372636453506265326320))).map Grid.toRows)
private def box18116_8_gram14_run0 : Option (Grid 12) := box18116_8_gram14_run0Rows.map Grid.ofRows
private theorem box18116_8_gram14_run0_eq : (box18116_8_gram10_right.bind (run row18116Orientation.signs 27 0xa364a654a35454a3a473a6536453a3526532324054105310a3b7b3974286b3768276a265a7b4b6939763746372636453506265326320)) = box18116_8_gram14_run0 := by decide +kernel

private theorem box18116_8_gram14_run : box18116_8_gram10_right.bind (run row18116Orientation.signs 27 0xa364a654a35454a3a473a6536453a3526532324054105310a3b7b3974286b3768276a265a7b4b6939763746372636453506265326320) = box18116_8_gram14_run0 :=
  box18116_8_gram14_run0_eq

def box18116_8_gram14 : Tree 12 := .close 27 0xa364a654a35454a3a473a6536453a3526532324054105310a3b7b3974286b3768276a265a7b4b6939763746372636453506265326320
private theorem box18116_8_gram14_checked : box18116_8_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram14_run (by decide +kernel)

def box18116_8_gram10 : Tree 12 := .split 4 0x6194913292636394 0 6 (143516003495739) box18116_8_gram11 box18116_8_gram14
private theorem box18116_8_gram10_checked : box18116_8_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_8_gram10_run box18116_8_gram10_left_eq box18116_8_gram10_right_eq box18116_8_gram11_checked box18116_8_gram14_checked

private def box18116_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram9_right.bind (run row18116Orientation.signs 1 0x9864))).map Grid.toRows)
private def box18116_8_gram15_run0 : Option (Grid 12) := box18116_8_gram15_run0Rows.map Grid.ofRows
private theorem box18116_8_gram15_run0_eq : (box18116_8_gram9_right.bind (run row18116Orientation.signs 1 0x9864)) = box18116_8_gram15_run0 := by decide +kernel

private theorem box18116_8_gram15_run : box18116_8_gram9_right.bind (run row18116Orientation.signs 1 0x9864) = box18116_8_gram15_run0 :=
  box18116_8_gram15_run0_eq

private def box18116_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram15_run0 0 0 0 6 (143516003495739) false).map Grid.toRows)
private def box18116_8_gram15_left : Option (Grid 12) := box18116_8_gram15_leftRows.map Grid.ofRows
private theorem box18116_8_gram15_left_eq : splitChild? row18116Orientation.signs box18116_8_gram15_run0 0 0 0 6 (143516003495739) false = box18116_8_gram15_left := by decide +kernel

private def box18116_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram15_run0 0 0 0 6 (143516003495739) true).map Grid.toRows)
private def box18116_8_gram15_right : Option (Grid 12) := box18116_8_gram15_rightRows.map Grid.ofRows
private theorem box18116_8_gram15_right_eq : splitChild? row18116Orientation.signs box18116_8_gram15_run0 0 0 0 6 (143516003495739) true = box18116_8_gram15_right := by decide +kernel

private def box18116_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram15_left.bind (run row18116Orientation.signs 7 0x4286829492644260429692636340))).map Grid.toRows)
private def box18116_8_gram16_run0 : Option (Grid 12) := box18116_8_gram16_run0Rows.map Grid.ofRows
private theorem box18116_8_gram16_run0_eq : (box18116_8_gram15_left.bind (run row18116Orientation.signs 7 0x4286829492644260429692636340)) = box18116_8_gram16_run0 := by decide +kernel

private theorem box18116_8_gram16_run : box18116_8_gram15_left.bind (run row18116Orientation.signs 7 0x4286829492644260429692636340) = box18116_8_gram16_run0 :=
  box18116_8_gram16_run0_eq

def box18116_8_gram16 : Tree 12 := .close 7 0x4286829492644260429692636340
private theorem box18116_8_gram16_checked : box18116_8_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box18116_8_gram16_run (by decide +kernel)

private def box18116_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram15_right.bind (run row18116Orientation.signs 13 0x4210428682949263423163502150827672635062653263406320))).map Grid.toRows)
private def box18116_8_gram17_run0 : Option (Grid 12) := box18116_8_gram17_run0Rows.map Grid.ofRows
private theorem box18116_8_gram17_run0_eq : (box18116_8_gram15_right.bind (run row18116Orientation.signs 13 0x4210428682949263423163502150827672635062653263406320)) = box18116_8_gram17_run0 := by decide +kernel

private theorem box18116_8_gram17_run : box18116_8_gram15_right.bind (run row18116Orientation.signs 13 0x4210428682949263423163502150827672635062653263406320) = box18116_8_gram17_run0 :=
  box18116_8_gram17_run0_eq

def box18116_8_gram17 : Tree 12 := .close 13 0x4210428682949263423163502150827672635062653263406320
private theorem box18116_8_gram17_checked : box18116_8_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram17_run (by decide +kernel)

def box18116_8_gram15 : Tree 12 := .split 1 0x9864 0 6 (143516003495739) box18116_8_gram16 box18116_8_gram17
private theorem box18116_8_gram15_checked : box18116_8_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box18116_8_gram15_run box18116_8_gram15_left_eq box18116_8_gram15_right_eq box18116_8_gram16_checked box18116_8_gram17_checked

def box18116_8_gram9 : Tree 12 := .split 2 0xa3416320 4 6 (-165531793823423) box18116_8_gram10 box18116_8_gram15
private theorem box18116_8_gram9_checked : box18116_8_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_8_gram9_run box18116_8_gram9_left_eq box18116_8_gram9_right_eq box18116_8_gram10_checked box18116_8_gram15_checked

def box18116_8_gram1 : Tree 12 := .split 14 0x42105021213032102153321021536052502121303210215321303210 0 6 (103087680463190) box18116_8_gram2 box18116_8_gram9
private theorem box18116_8_gram1_checked : box18116_8_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_8_gram1_run box18116_8_gram1_left_eq box18116_8_gram1_right_eq box18116_8_gram2_checked box18116_8_gram9_checked

private def box18116_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram0_right.bind (run row18116Orientation.signs 28 0x63204210321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694618498642153502121303210))).map Grid.toRows)
private def box18116_8_gram18_run0 : Option (Grid 12) := box18116_8_gram18_run0Rows.map Grid.ofRows
private theorem box18116_8_gram18_run0_eq : (box18116_8_gram0_right.bind (run row18116Orientation.signs 28 0x63204210321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694618498642153502121303210)) = box18116_8_gram18_run0 := by decide +kernel

private theorem box18116_8_gram18_run : box18116_8_gram0_right.bind (run row18116Orientation.signs 28 0x63204210321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694618498642153502121303210) = box18116_8_gram18_run0 :=
  box18116_8_gram18_run0_eq

private def box18116_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram18_run0 0 0 0 6 (123911286897744) false).map Grid.toRows)
private def box18116_8_gram18_left : Option (Grid 12) := box18116_8_gram18_leftRows.map Grid.ofRows
private theorem box18116_8_gram18_left_eq : splitChild? row18116Orientation.signs box18116_8_gram18_run0 0 0 0 6 (123911286897744) false = box18116_8_gram18_left := by decide +kernel

private def box18116_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_8_gram18_run0 0 0 0 6 (123911286897744) true).map Grid.toRows)
private def box18116_8_gram18_right : Option (Grid 12) := box18116_8_gram18_rightRows.map Grid.ofRows
private theorem box18116_8_gram18_right_eq : splitChild? row18116Orientation.signs box18116_8_gram18_run0 0 0 0 6 (123911286897744) true = box18116_8_gram18_right := by decide +kernel

private def box18116_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120))).map Grid.toRows)
private def box18116_8_gram19_run0 : Option (Grid 12) := box18116_8_gram19_run0Rows.map Grid.ofRows
private theorem box18116_8_gram19_run0_eq : (box18116_8_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120)) = box18116_8_gram19_run0 := by decide +kernel

private theorem box18116_8_gram19_run : box18116_8_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120) = box18116_8_gram19_run0 :=
  box18116_8_gram19_run0_eq

def box18116_8_gram19 : Tree 12 := .close 5 0x65326341654061406120
private theorem box18116_8_gram19_checked : box18116_8_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box18116_8_gram19_run (by decide +kernel)

private def box18116_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_8_gram18_right.bind (run row18116Orientation.signs 6 0x642042969286827672636320))).map Grid.toRows)
private def box18116_8_gram20_run0 : Option (Grid 12) := box18116_8_gram20_run0Rows.map Grid.ofRows
private theorem box18116_8_gram20_run0_eq : (box18116_8_gram18_right.bind (run row18116Orientation.signs 6 0x642042969286827672636320)) = box18116_8_gram20_run0 := by decide +kernel

private theorem box18116_8_gram20_run : box18116_8_gram18_right.bind (run row18116Orientation.signs 6 0x642042969286827672636320) = box18116_8_gram20_run0 :=
  box18116_8_gram20_run0_eq

def box18116_8_gram20 : Tree 12 := .close 6 0x642042969286827672636320
private theorem box18116_8_gram20_checked : box18116_8_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box18116_8_gram20_run (by decide +kernel)

def box18116_8_gram18 : Tree 12 := .split 28 0x63204210321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694618498642153502121303210 0 6 (123911286897744) box18116_8_gram19 box18116_8_gram20
private theorem box18116_8_gram18_checked : box18116_8_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_8_gram18_run box18116_8_gram18_left_eq box18116_8_gram18_right_eq box18116_8_gram19_checked box18116_8_gram20_checked

def box18116_8_gram0 : Tree 12 := .split 15 0x423121303210215342302130321064972153904354a17481804121303210 4 6 (-123950781345937) box18116_8_gram1 box18116_8_gram18
private theorem box18116_8_gram0_checked : box18116_8_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_8_start = true :=
  Tree.checkToFrom_split_eq box18116_8_gram0_run box18116_8_gram0_left_eq box18116_8_gram0_right_eq box18116_8_gram1_checked box18116_8_gram18_checked

def box18116_8 : CoherenceTree 12 := .box box18116_8_gram0

theorem box18116_8_checked : box18116_8.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18116_8_gram0)
    box18116_8_start_eq box18116_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
