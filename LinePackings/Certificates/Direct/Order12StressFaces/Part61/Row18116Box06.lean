module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18116_6_start : Option (Grid 12) := box18116_6_startRows.map Grid.ofRows
private theorem box18116_6_start_eq : (some (angleStart row18116Pattern row18116Cuts (206004498580110, 206373934487043))) = box18116_6_start := by decide +kernel

private def box18116_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_start.bind (run row18116Orientation.signs 21 0x2153213032102153423121303210215354a14230213032106497a7b42153904374818041723021303210))).map Grid.toRows)
private def box18116_6_gram0_run0 : Option (Grid 12) := box18116_6_gram0_run0Rows.map Grid.ofRows
private theorem box18116_6_gram0_run0_eq : (box18116_6_start.bind (run row18116Orientation.signs 21 0x2153213032102153423121303210215354a14230213032106497a7b42153904374818041723021303210)) = box18116_6_gram0_run0 := by decide +kernel

private theorem box18116_6_gram0_run : box18116_6_start.bind (run row18116Orientation.signs 21 0x2153213032102153423121303210215354a14230213032106497a7b42153904374818041723021303210) = box18116_6_gram0_run0 :=
  box18116_6_gram0_run0_eq

private def box18116_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram0_run0 0 0 4 6 (-121260457671213) false).map Grid.toRows)
private def box18116_6_gram0_left : Option (Grid 12) := box18116_6_gram0_leftRows.map Grid.ofRows
private theorem box18116_6_gram0_left_eq : splitChild? row18116Orientation.signs box18116_6_gram0_run0 0 0 4 6 (-121260457671213) false = box18116_6_gram0_left := by decide +kernel

private def box18116_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram0_run0 0 0 4 6 (-121260457671213) true).map Grid.toRows)
private def box18116_6_gram0_right : Option (Grid 12) := box18116_6_gram0_rightRows.map Grid.ofRows
private theorem box18116_6_gram0_right_eq : splitChild? row18116Orientation.signs box18116_6_gram0_run0 0 0 4 6 (-121260457671213) true = box18116_6_gram0_right := by decide +kernel

private def box18116_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram0_left.bind (run row18116Orientation.signs 11 0x60525021213042103210215321303210215321303210))).map Grid.toRows)
private def box18116_6_gram1_run0 : Option (Grid 12) := box18116_6_gram1_run0Rows.map Grid.ofRows
private theorem box18116_6_gram1_run0_eq : (box18116_6_gram0_left.bind (run row18116Orientation.signs 11 0x60525021213042103210215321303210215321303210)) = box18116_6_gram1_run0 := by decide +kernel

private theorem box18116_6_gram1_run : box18116_6_gram0_left.bind (run row18116Orientation.signs 11 0x60525021213042103210215321303210215321303210) = box18116_6_gram1_run0 :=
  box18116_6_gram1_run0_eq

private def box18116_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram1_run0 0 0 0 6 (101325431941435) false).map Grid.toRows)
private def box18116_6_gram1_left : Option (Grid 12) := box18116_6_gram1_leftRows.map Grid.ofRows
private theorem box18116_6_gram1_left_eq : splitChild? row18116Orientation.signs box18116_6_gram1_run0 0 0 0 6 (101325431941435) false = box18116_6_gram1_left := by decide +kernel

private def box18116_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram1_run0 0 0 0 6 (101325431941435) true).map Grid.toRows)
private def box18116_6_gram1_right : Option (Grid 12) := box18116_6_gram1_rightRows.map Grid.ofRows
private theorem box18116_6_gram1_right_eq : splitChild? row18116Orientation.signs box18116_6_gram1_run0 0 0 0 6 (101325431941435) true = box18116_6_gram1_right := by decide +kernel

private theorem box18116_6_gram2_run : box18116_6_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_6_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_6_gram1_left

private def box18116_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram1_left 0 0 4 6 (-163817196079128) false).map Grid.toRows)
private def box18116_6_gram2_left : Option (Grid 12) := box18116_6_gram2_leftRows.map Grid.ofRows
private theorem box18116_6_gram2_left_eq : splitChild? row18116Orientation.signs box18116_6_gram1_left 0 0 4 6 (-163817196079128) false = box18116_6_gram2_left := by decide +kernel

private def box18116_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram1_left 0 0 4 6 (-163817196079128) true).map Grid.toRows)
private def box18116_6_gram2_right : Option (Grid 12) := box18116_6_gram2_rightRows.map Grid.ofRows
private theorem box18116_6_gram2_right_eq : splitChild? row18116Orientation.signs box18116_6_gram1_left 0 0 4 6 (-163817196079128) true = box18116_6_gram2_right := by decide +kernel

private def box18116_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram2_left.bind (run row18116Orientation.signs 9 0x608480646480809660949084986490648064))).map Grid.toRows)
private def box18116_6_gram3_run0 : Option (Grid 12) := box18116_6_gram3_run0Rows.map Grid.ofRows
private theorem box18116_6_gram3_run0_eq : (box18116_6_gram2_left.bind (run row18116Orientation.signs 9 0x608480646480809660949084986490648064)) = box18116_6_gram3_run0 := by decide +kernel

private theorem box18116_6_gram3_run : box18116_6_gram2_left.bind (run row18116Orientation.signs 9 0x608480646480809660949084986490648064) = box18116_6_gram3_run0 :=
  box18116_6_gram3_run0_eq

def box18116_6_gram3 : Tree 12 := .close 9 0x608480646480809660949084986490648064
private theorem box18116_6_gram3_checked : box18116_6_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_6_gram3_run (by decide +kernel)

private def box18116_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_6_gram4_run0 : Option (Grid 12) := box18116_6_gram4_run0Rows.map Grid.ofRows
private theorem box18116_6_gram4_run0_eq : (box18116_6_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_6_gram4_run0 := by decide +kernel

private theorem box18116_6_gram4_run : box18116_6_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_6_gram4_run0 :=
  box18116_6_gram4_run0_eq

def box18116_6_gram4 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_6_gram4_checked : box18116_6_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_6_gram4_run (by decide +kernel)

def box18116_6_gram2 : Tree 12 := .split 0 0x0 4 6 (-163817196079128) box18116_6_gram3 box18116_6_gram4
private theorem box18116_6_gram2_checked : box18116_6_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_6_gram2_run box18116_6_gram2_left_eq box18116_6_gram2_right_eq box18116_6_gram3_checked box18116_6_gram4_checked

private def box18116_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram1_right.bind (run row18116Orientation.signs 7 0xa341541050626152653263406320))).map Grid.toRows)
private def box18116_6_gram5_run0 : Option (Grid 12) := box18116_6_gram5_run0Rows.map Grid.ofRows
private theorem box18116_6_gram5_run0_eq : (box18116_6_gram1_right.bind (run row18116Orientation.signs 7 0xa341541050626152653263406320)) = box18116_6_gram5_run0 := by decide +kernel

private theorem box18116_6_gram5_run : box18116_6_gram1_right.bind (run row18116Orientation.signs 7 0xa341541050626152653263406320) = box18116_6_gram5_run0 :=
  box18116_6_gram5_run0_eq

private def box18116_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram5_run0 0 0 4 6 (-163817196079128) false).map Grid.toRows)
private def box18116_6_gram5_left : Option (Grid 12) := box18116_6_gram5_leftRows.map Grid.ofRows
private theorem box18116_6_gram5_left_eq : splitChild? row18116Orientation.signs box18116_6_gram5_run0 0 0 4 6 (-163817196079128) false = box18116_6_gram5_left := by decide +kernel

private def box18116_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram5_run0 0 0 4 6 (-163817196079128) true).map Grid.toRows)
private def box18116_6_gram5_right : Option (Grid 12) := box18116_6_gram5_rightRows.map Grid.ofRows
private theorem box18116_6_gram5_right_eq : splitChild? row18116Orientation.signs box18116_6_gram5_run0 0 0 4 6 (-163817196079128) true = box18116_6_gram5_right := by decide +kernel

private def box18116_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram5_left.bind (run row18116Orientation.signs 32 0x214021303210428621866152653282718276726132402130421072632153768132402130421042868293926361526532324021304210428661948293926391323240428682939263839463949864))).map Grid.toRows)
private def box18116_6_gram6_run0 : Option (Grid 12) := box18116_6_gram6_run0Rows.map Grid.ofRows
private theorem box18116_6_gram6_run0_eq : (box18116_6_gram5_left.bind (run row18116Orientation.signs 32 0x214021303210428621866152653282718276726132402130421072632153768132402130421042868293926361526532324021304210428661948293926391323240428682939263839463949864)) = box18116_6_gram6_run0 := by decide +kernel

private def box18116_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram6_run0.bind (run row18116Orientation.signs 7 0x2140213032104286218661526532))).map Grid.toRows)
private def box18116_6_gram6_run32 : Option (Grid 12) := box18116_6_gram6_run32Rows.map Grid.ofRows
private theorem box18116_6_gram6_run32_eq : (box18116_6_gram6_run0.bind (run row18116Orientation.signs 7 0x2140213032104286218661526532)) = box18116_6_gram6_run32 := by decide +kernel

private theorem box18116_6_gram6_run : box18116_6_gram5_left.bind (run row18116Orientation.signs 39 0x214021303210428621866152653282718276726132402130421072632153768132402130421042868293926361526532324021304210428661948293926391323240428682939263839463949864) = box18116_6_gram6_run32 :=
  run_from_eq row18116Orientation.signs 32 7 0x214021303210428621866152653282718276726132402130421072632153768132402130421042868293926361526532324021304210428661948293926391323240428682939263839463949864 box18116_6_gram6_run0_eq (box18116_6_gram6_run32_eq)

def box18116_6_gram6 : Tree 12 := .close 39 0x214021303210428621866152653282718276726132402130421072632153768132402130421042868293926361526532324021304210428661948293926391323240428682939263839463949864
private theorem box18116_6_gram6_checked : box18116_6_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_6_gram6_run (by decide +kernel)

private def box18116_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram5_right.bind (run row18116Orientation.signs 10 0x6194918661949186619491866194918498646354))).map Grid.toRows)
private def box18116_6_gram7_run0 : Option (Grid 12) := box18116_6_gram7_run0Rows.map Grid.ofRows
private theorem box18116_6_gram7_run0_eq : (box18116_6_gram5_right.bind (run row18116Orientation.signs 10 0x6194918661949186619491866194918498646354)) = box18116_6_gram7_run0 := by decide +kernel

private theorem box18116_6_gram7_run : box18116_6_gram5_right.bind (run row18116Orientation.signs 10 0x6194918661949186619491866194918498646354) = box18116_6_gram7_run0 :=
  box18116_6_gram7_run0_eq

private def box18116_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram7_run0 0 0 0 6 (141956093869164) false).map Grid.toRows)
private def box18116_6_gram7_left : Option (Grid 12) := box18116_6_gram7_leftRows.map Grid.ofRows
private theorem box18116_6_gram7_left_eq : splitChild? row18116Orientation.signs box18116_6_gram7_run0 0 0 0 6 (141956093869164) false = box18116_6_gram7_left := by decide +kernel

private def box18116_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_6_gram7_run0 0 0 0 6 (141956093869164) true).map Grid.toRows)
private def box18116_6_gram7_right : Option (Grid 12) := box18116_6_gram7_rightRows.map Grid.ofRows
private theorem box18116_6_gram7_right_eq : splitChild? row18116Orientation.signs box18116_6_gram7_run0 0 0 0 6 (141956093869164) true = box18116_6_gram7_right := by decide +kernel

private def box18116_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram7_left.bind (run row18116Orientation.signs 13 0x5041502154606540214042868276726365327681426063406120))).map Grid.toRows)
private def box18116_6_gram8_run0 : Option (Grid 12) := box18116_6_gram8_run0Rows.map Grid.ofRows
private theorem box18116_6_gram8_run0_eq : (box18116_6_gram7_left.bind (run row18116Orientation.signs 13 0x5041502154606540214042868276726365327681426063406120)) = box18116_6_gram8_run0 := by decide +kernel

private theorem box18116_6_gram8_run : box18116_6_gram7_left.bind (run row18116Orientation.signs 13 0x5041502154606540214042868276726365327681426063406120) = box18116_6_gram8_run0 :=
  box18116_6_gram8_run0_eq

def box18116_6_gram8 : Tree 12 := .close 13 0x5041502154606540214042868276726365327681426063406120
private theorem box18116_6_gram8_checked : box18116_6_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_6_gram8_run (by decide +kernel)

private def box18116_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram7_right.bind (run row18116Orientation.signs 26 0x40a5a065a654a6535062a052604265324231502163502150324054105310a3b7b3974286b3768276a26597637263506263406320))).map Grid.toRows)
private def box18116_6_gram9_run0 : Option (Grid 12) := box18116_6_gram9_run0Rows.map Grid.ofRows
private theorem box18116_6_gram9_run0_eq : (box18116_6_gram7_right.bind (run row18116Orientation.signs 26 0x40a5a065a654a6535062a052604265324231502163502150324054105310a3b7b3974286b3768276a26597637263506263406320)) = box18116_6_gram9_run0 := by decide +kernel

private theorem box18116_6_gram9_run : box18116_6_gram7_right.bind (run row18116Orientation.signs 26 0x40a5a065a654a6535062a052604265324231502163502150324054105310a3b7b3974286b3768276a26597637263506263406320) = box18116_6_gram9_run0 :=
  box18116_6_gram9_run0_eq

def box18116_6_gram9 : Tree 12 := .close 26 0x40a5a065a654a6535062a052604265324231502163502150324054105310a3b7b3974286b3768276a26597637263506263406320
private theorem box18116_6_gram9_checked : box18116_6_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box18116_6_gram9_run (by decide +kernel)

def box18116_6_gram7 : Tree 12 := .split 10 0x6194918661949186619491866194918498646354 0 6 (141956093869164) box18116_6_gram8 box18116_6_gram9
private theorem box18116_6_gram7_checked : box18116_6_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box18116_6_gram7_run box18116_6_gram7_left_eq box18116_6_gram7_right_eq box18116_6_gram8_checked box18116_6_gram9_checked

def box18116_6_gram5 : Tree 12 := .split 7 0xa341541050626152653263406320 4 6 (-163817196079128) box18116_6_gram6 box18116_6_gram7
private theorem box18116_6_gram5_checked : box18116_6_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_6_gram5_run box18116_6_gram5_left_eq box18116_6_gram5_right_eq box18116_6_gram6_checked box18116_6_gram7_checked

def box18116_6_gram1 : Tree 12 := .split 11 0x60525021213042103210215321303210215321303210 0 6 (101325431941435) box18116_6_gram2 box18116_6_gram5
private theorem box18116_6_gram1_checked : box18116_6_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_6_gram1_run box18116_6_gram1_left_eq box18116_6_gram1_right_eq box18116_6_gram2_checked box18116_6_gram5_checked

private def box18116_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_6_gram0_right.bind (run row18116Orientation.signs 22 0x4296928682944296928682717230706472636052502121304210321063977496978663949864215321303210))).map Grid.toRows)
private def box18116_6_gram10_run0 : Option (Grid 12) := box18116_6_gram10_run0Rows.map Grid.ofRows
private theorem box18116_6_gram10_run0_eq : (box18116_6_gram0_right.bind (run row18116Orientation.signs 22 0x4296928682944296928682717230706472636052502121304210321063977496978663949864215321303210)) = box18116_6_gram10_run0 := by decide +kernel

private theorem box18116_6_gram10_run : box18116_6_gram0_right.bind (run row18116Orientation.signs 22 0x4296928682944296928682717230706472636052502121304210321063977496978663949864215321303210) = box18116_6_gram10_run0 :=
  box18116_6_gram10_run0_eq

def box18116_6_gram10 : Tree 12 := .close 22 0x4296928682944296928682717230706472636052502121304210321063977496978663949864215321303210
private theorem box18116_6_gram10_checked : box18116_6_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_6_gram10_run (by decide +kernel)

def box18116_6_gram0 : Tree 12 := .split 21 0x2153213032102153423121303210215354a14230213032106497a7b42153904374818041723021303210 4 6 (-121260457671213) box18116_6_gram1 box18116_6_gram10
private theorem box18116_6_gram0_checked : box18116_6_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_6_start = true :=
  Tree.checkToFrom_split_eq box18116_6_gram0_run box18116_6_gram0_left_eq box18116_6_gram0_right_eq box18116_6_gram1_checked box18116_6_gram10_checked

def box18116_6 : CoherenceTree 12 := .box box18116_6_gram0

theorem box18116_6_checked : box18116_6.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18116_6_gram0)
    box18116_6_start_eq box18116_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
