module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18116_5_start : Option (Grid 12) := box18116_5_startRows.map Grid.ofRows
private theorem box18116_5_start_eq : (some (angleStart row18116Pattern row18116Cuts (205635062673177, 206004498580110))) = box18116_5_start := by decide +kernel

private def box18116_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_start.bind (run row18116Orientation.signs 25 0x2153213032102153213032102153213032102153423121303210215342302130321064972153904374818041723021303210))).map Grid.toRows)
private def box18116_5_gram0_run0 : Option (Grid 12) := box18116_5_gram0_run0Rows.map Grid.ofRows
private theorem box18116_5_gram0_run0_eq : (box18116_5_start.bind (run row18116Orientation.signs 25 0x2153213032102153213032102153213032102153423121303210215342302130321064972153904374818041723021303210)) = box18116_5_gram0_run0 := by decide +kernel

private theorem box18116_5_gram0_run : box18116_5_start.bind (run row18116Orientation.signs 25 0x2153213032102153213032102153213032102153423121303210215342302130321064972153904374818041723021303210) = box18116_5_gram0_run0 :=
  box18116_5_gram0_run0_eq

private def box18116_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram0_run0 0 0 4 6 (-119953948935385) false).map Grid.toRows)
private def box18116_5_gram0_left : Option (Grid 12) := box18116_5_gram0_leftRows.map Grid.ofRows
private theorem box18116_5_gram0_left_eq : splitChild? row18116Orientation.signs box18116_5_gram0_run0 0 0 4 6 (-119953948935385) false = box18116_5_gram0_left := by decide +kernel

private def box18116_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram0_run0 0 0 4 6 (-119953948935385) true).map Grid.toRows)
private def box18116_5_gram0_right : Option (Grid 12) := box18116_5_gram0_rightRows.map Grid.ofRows
private theorem box18116_5_gram0_right_eq : splitChild? row18116Orientation.signs box18116_5_gram0_run0 0 0 4 6 (-119953948935385) true = box18116_5_gram0_right := by decide +kernel

private def box18116_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram0_left.bind (run row18116Orientation.signs 3 0x421060525021))).map Grid.toRows)
private def box18116_5_gram1_run0 : Option (Grid 12) := box18116_5_gram1_run0Rows.map Grid.ofRows
private theorem box18116_5_gram1_run0_eq : (box18116_5_gram0_left.bind (run row18116Orientation.signs 3 0x421060525021)) = box18116_5_gram1_run0 := by decide +kernel

private theorem box18116_5_gram1_run : box18116_5_gram0_left.bind (run row18116Orientation.signs 3 0x421060525021) = box18116_5_gram1_run0 :=
  box18116_5_gram1_run0_eq

private def box18116_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram1_run0 0 0 0 6 (100452221312578) false).map Grid.toRows)
private def box18116_5_gram1_left : Option (Grid 12) := box18116_5_gram1_leftRows.map Grid.ofRows
private theorem box18116_5_gram1_left_eq : splitChild? row18116Orientation.signs box18116_5_gram1_run0 0 0 0 6 (100452221312578) false = box18116_5_gram1_left := by decide +kernel

private def box18116_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram1_run0 0 0 0 6 (100452221312578) true).map Grid.toRows)
private def box18116_5_gram1_right : Option (Grid 12) := box18116_5_gram1_rightRows.map Grid.ofRows
private theorem box18116_5_gram1_right_eq : splitChild? row18116Orientation.signs box18116_5_gram1_run0 0 0 0 6 (100452221312578) true = box18116_5_gram1_right := by decide +kernel

private theorem box18116_5_gram2_run : box18116_5_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_5_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_5_gram1_left

private def box18116_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram1_left 0 0 4 6 (-162979223757748) false).map Grid.toRows)
private def box18116_5_gram2_left : Option (Grid 12) := box18116_5_gram2_leftRows.map Grid.ofRows
private theorem box18116_5_gram2_left_eq : splitChild? row18116Orientation.signs box18116_5_gram1_left 0 0 4 6 (-162979223757748) false = box18116_5_gram2_left := by decide +kernel

private def box18116_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram1_left 0 0 4 6 (-162979223757748) true).map Grid.toRows)
private def box18116_5_gram2_right : Option (Grid 12) := box18116_5_gram2_rightRows.map Grid.ofRows
private theorem box18116_5_gram2_right_eq : splitChild? row18116Orientation.signs box18116_5_gram1_left 0 0 4 6 (-162979223757748) true = box18116_5_gram2_right := by decide +kernel

private def box18116_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram2_left.bind (run row18116Orientation.signs 7 0x6084809660949084986490648064))).map Grid.toRows)
private def box18116_5_gram3_run0 : Option (Grid 12) := box18116_5_gram3_run0Rows.map Grid.ofRows
private theorem box18116_5_gram3_run0_eq : (box18116_5_gram2_left.bind (run row18116Orientation.signs 7 0x6084809660949084986490648064)) = box18116_5_gram3_run0 := by decide +kernel

private theorem box18116_5_gram3_run : box18116_5_gram2_left.bind (run row18116Orientation.signs 7 0x6084809660949084986490648064) = box18116_5_gram3_run0 :=
  box18116_5_gram3_run0_eq

def box18116_5_gram3 : Tree 12 := .close 7 0x6084809660949084986490648064
private theorem box18116_5_gram3_checked : box18116_5_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_5_gram3_run (by decide +kernel)

private def box18116_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_5_gram4_run0 : Option (Grid 12) := box18116_5_gram4_run0Rows.map Grid.ofRows
private theorem box18116_5_gram4_run0_eq : (box18116_5_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_5_gram4_run0 := by decide +kernel

private theorem box18116_5_gram4_run : box18116_5_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_5_gram4_run0 :=
  box18116_5_gram4_run0_eq

def box18116_5_gram4 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_5_gram4_checked : box18116_5_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_5_gram4_run (by decide +kernel)

def box18116_5_gram2 : Tree 12 := .split 0 0x0 4 6 (-162979223757748) box18116_5_gram3 box18116_5_gram4
private theorem box18116_5_gram2_checked : box18116_5_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_5_gram2_run box18116_5_gram2_left_eq box18116_5_gram2_right_eq box18116_5_gram3_checked box18116_5_gram4_checked

private def box18116_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320))).map Grid.toRows)
private def box18116_5_gram5_run0 : Option (Grid 12) := box18116_5_gram5_run0Rows.map Grid.ofRows
private theorem box18116_5_gram5_run0_eq : (box18116_5_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320)) = box18116_5_gram5_run0 := by decide +kernel

private theorem box18116_5_gram5_run : box18116_5_gram1_right.bind (run row18116Orientation.signs 4 0x6152653263406320) = box18116_5_gram5_run0 :=
  box18116_5_gram5_run0_eq

private def box18116_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram5_run0 0 0 4 6 (-162979223757748) false).map Grid.toRows)
private def box18116_5_gram5_left : Option (Grid 12) := box18116_5_gram5_leftRows.map Grid.ofRows
private theorem box18116_5_gram5_left_eq : splitChild? row18116Orientation.signs box18116_5_gram5_run0 0 0 4 6 (-162979223757748) false = box18116_5_gram5_left := by decide +kernel

private def box18116_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram5_run0 0 0 4 6 (-162979223757748) true).map Grid.toRows)
private def box18116_5_gram5_right : Option (Grid 12) := box18116_5_gram5_rightRows.map Grid.ofRows
private theorem box18116_5_gram5_right_eq : splitChild? row18116Orientation.signs box18116_5_gram5_run0 0 0 4 6 (-162979223757748) true = box18116_5_gram5_right := by decide +kernel

private def box18116_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram5_left.bind (run row18116Orientation.signs 21 0x214021304210428621438271324021304210428682939263726321533240428682939263839463949864))).map Grid.toRows)
private def box18116_5_gram6_run0 : Option (Grid 12) := box18116_5_gram6_run0Rows.map Grid.ofRows
private theorem box18116_5_gram6_run0_eq : (box18116_5_gram5_left.bind (run row18116Orientation.signs 21 0x214021304210428621438271324021304210428682939263726321533240428682939263839463949864)) = box18116_5_gram6_run0 := by decide +kernel

private theorem box18116_5_gram6_run : box18116_5_gram5_left.bind (run row18116Orientation.signs 21 0x214021304210428621438271324021304210428682939263726321533240428682939263839463949864) = box18116_5_gram6_run0 :=
  box18116_5_gram6_run0_eq

def box18116_5_gram6 : Tree 12 := .close 21 0x214021304210428621438271324021304210428682939263726321533240428682939263839463949864
private theorem box18116_5_gram6_checked : box18116_5_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_5_gram6_run (by decide +kernel)

private def box18116_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram5_right.bind (run row18116Orientation.signs 10 0x7681619491866194918661949186619491849864))).map Grid.toRows)
private def box18116_5_gram7_run0 : Option (Grid 12) := box18116_5_gram7_run0Rows.map Grid.ofRows
private theorem box18116_5_gram7_run0_eq : (box18116_5_gram5_right.bind (run row18116Orientation.signs 10 0x7681619491866194918661949186619491849864)) = box18116_5_gram7_run0 := by decide +kernel

private theorem box18116_5_gram7_run : box18116_5_gram5_right.bind (run row18116Orientation.signs 10 0x7681619491866194918661949186619491849864) = box18116_5_gram7_run0 :=
  box18116_5_gram7_run0_eq

private def box18116_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram7_run0 0 0 0 6 (141186554850024) false).map Grid.toRows)
private def box18116_5_gram7_left : Option (Grid 12) := box18116_5_gram7_leftRows.map Grid.ofRows
private theorem box18116_5_gram7_left_eq : splitChild? row18116Orientation.signs box18116_5_gram7_run0 0 0 0 6 (141186554850024) false = box18116_5_gram7_left := by decide +kernel

private def box18116_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_5_gram7_run0 0 0 0 6 (141186554850024) true).map Grid.toRows)
private def box18116_5_gram7_right : Option (Grid 12) := box18116_5_gram7_rightRows.map Grid.ofRows
private theorem box18116_5_gram7_right_eq : splitChild? row18116Orientation.signs box18116_5_gram7_run0 0 0 0 6 (141186554850024) true = box18116_5_gram7_right := by decide +kernel

private def box18116_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram7_left.bind (run row18116Orientation.signs 9 0x642042868276726376816341426063406120))).map Grid.toRows)
private def box18116_5_gram8_run0 : Option (Grid 12) := box18116_5_gram8_run0Rows.map Grid.ofRows
private theorem box18116_5_gram8_run0_eq : (box18116_5_gram7_left.bind (run row18116Orientation.signs 9 0x642042868276726376816341426063406120)) = box18116_5_gram8_run0 := by decide +kernel

private theorem box18116_5_gram8_run : box18116_5_gram7_left.bind (run row18116Orientation.signs 9 0x642042868276726376816341426063406120) = box18116_5_gram8_run0 :=
  box18116_5_gram8_run0_eq

def box18116_5_gram8 : Tree 12 := .close 9 0x642042868276726376816341426063406120
private theorem box18116_5_gram8_checked : box18116_5_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_5_gram8_run (by decide +kernel)

private def box18116_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram7_right.bind (run row18116Orientation.signs 8 0x21502140428682767263506263406320))).map Grid.toRows)
private def box18116_5_gram9_run0 : Option (Grid 12) := box18116_5_gram9_run0Rows.map Grid.ofRows
private theorem box18116_5_gram9_run0_eq : (box18116_5_gram7_right.bind (run row18116Orientation.signs 8 0x21502140428682767263506263406320)) = box18116_5_gram9_run0 := by decide +kernel

private theorem box18116_5_gram9_run : box18116_5_gram7_right.bind (run row18116Orientation.signs 8 0x21502140428682767263506263406320) = box18116_5_gram9_run0 :=
  box18116_5_gram9_run0_eq

def box18116_5_gram9 : Tree 12 := .close 8 0x21502140428682767263506263406320
private theorem box18116_5_gram9_checked : box18116_5_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box18116_5_gram9_run (by decide +kernel)

def box18116_5_gram7 : Tree 12 := .split 10 0x7681619491866194918661949186619491849864 0 6 (141186554850024) box18116_5_gram8 box18116_5_gram9
private theorem box18116_5_gram7_checked : box18116_5_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box18116_5_gram7_run box18116_5_gram7_left_eq box18116_5_gram7_right_eq box18116_5_gram8_checked box18116_5_gram9_checked

def box18116_5_gram5 : Tree 12 := .split 4 0x6152653263406320 4 6 (-162979223757748) box18116_5_gram6 box18116_5_gram7
private theorem box18116_5_gram5_checked : box18116_5_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_5_gram5_run box18116_5_gram5_left_eq box18116_5_gram5_right_eq box18116_5_gram6_checked box18116_5_gram7_checked

def box18116_5_gram1 : Tree 12 := .split 3 0x421060525021 0 6 (100452221312578) box18116_5_gram2 box18116_5_gram5
private theorem box18116_5_gram1_checked : box18116_5_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_5_gram1_run box18116_5_gram1_left_eq box18116_5_gram1_right_eq box18116_5_gram2_checked box18116_5_gram5_checked

private def box18116_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_5_gram0_right.bind (run row18116Orientation.signs 23 0x21404210429692868271723021303210706472632153605250212130321063977496978663949864215321303210))).map Grid.toRows)
private def box18116_5_gram10_run0 : Option (Grid 12) := box18116_5_gram10_run0Rows.map Grid.ofRows
private theorem box18116_5_gram10_run0_eq : (box18116_5_gram0_right.bind (run row18116Orientation.signs 23 0x21404210429692868271723021303210706472632153605250212130321063977496978663949864215321303210)) = box18116_5_gram10_run0 := by decide +kernel

private theorem box18116_5_gram10_run : box18116_5_gram0_right.bind (run row18116Orientation.signs 23 0x21404210429692868271723021303210706472632153605250212130321063977496978663949864215321303210) = box18116_5_gram10_run0 :=
  box18116_5_gram10_run0_eq

def box18116_5_gram10 : Tree 12 := .close 23 0x21404210429692868271723021303210706472632153605250212130321063977496978663949864215321303210
private theorem box18116_5_gram10_checked : box18116_5_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_5_gram10_run (by decide +kernel)

def box18116_5_gram0 : Tree 12 := .split 25 0x2153213032102153213032102153213032102153423121303210215342302130321064972153904374818041723021303210 4 6 (-119953948935385) box18116_5_gram1 box18116_5_gram10
private theorem box18116_5_gram0_checked : box18116_5_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_5_start = true :=
  Tree.checkToFrom_split_eq box18116_5_gram0_run box18116_5_gram0_left_eq box18116_5_gram0_right_eq box18116_5_gram1_checked box18116_5_gram10_checked

def box18116_5 : CoherenceTree 12 := .box box18116_5_gram0

theorem box18116_5_checked : box18116_5.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18116_5_gram0)
    box18116_5_start_eq box18116_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
