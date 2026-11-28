module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11109_9_start : Option (Grid 12) := box11109_9_startRows.map Grid.ofRows
private theorem box11109_9_start_eq : (some (angleStart row11109Pattern row11109Cuts (207112806300908, 207482242207841))) = box11109_9_start := by decide +kernel

private def box11109_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_start.bind (run row11109Orientation.signs 3 0xa6978452a042))).map Grid.toRows)
private def box11109_9_gram0_run0 : Option (Grid 12) := box11109_9_gram0_run0Rows.map Grid.ofRows
private theorem box11109_9_gram0_run0_eq : (box11109_9_start.bind (run row11109Orientation.signs 3 0xa6978452a042)) = box11109_9_gram0_run0 := by decide +kernel

private theorem box11109_9_gram0_run : box11109_9_start.bind (run row11109Orientation.signs 3 0xa6978452a042) = box11109_9_gram0_run0 :=
  box11109_9_gram0_run0_eq

private def box11109_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram0_run0 0 0 5 9 (-115399824534878) false).map Grid.toRows)
private def box11109_9_gram0_left : Option (Grid 12) := box11109_9_gram0_leftRows.map Grid.ofRows
private theorem box11109_9_gram0_left_eq : splitChild? row11109Orientation.signs box11109_9_gram0_run0 0 0 5 9 (-115399824534878) false = box11109_9_gram0_left := by decide +kernel

private def box11109_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram0_run0 0 0 5 9 (-115399824534878) true).map Grid.toRows)
private def box11109_9_gram0_right : Option (Grid 12) := box11109_9_gram0_rightRows.map Grid.ofRows
private theorem box11109_9_gram0_right_eq : splitChild? row11109Orientation.signs box11109_9_gram0_run0 0 0 5 9 (-115399824534878) true = box11109_9_gram0_right := by decide +kernel

private def box11109_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_9_gram1_run0 : Option (Grid 12) := box11109_9_gram1_run0Rows.map Grid.ofRows
private theorem box11109_9_gram1_run0_eq : (box11109_9_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_9_gram1_run0 := by decide +kernel

private theorem box11109_9_gram1_run : box11109_9_gram0_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_9_gram1_run0 :=
  box11109_9_gram1_run0_eq

def box11109_9_gram1 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_9_gram1_checked : box11109_9_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box11109_9_gram1_run (by decide +kernel)

private theorem box11109_9_gram2_run : box11109_9_gram0_right.bind (run row11109Orientation.signs 0 0x0) = box11109_9_gram0_right :=
  run_from_zero row11109Orientation.signs 0 box11109_9_gram0_right

private def box11109_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram0_right 0 0 4 5 (114872357371953) false).map Grid.toRows)
private def box11109_9_gram2_left : Option (Grid 12) := box11109_9_gram2_leftRows.map Grid.ofRows
private theorem box11109_9_gram2_left_eq : splitChild? row11109Orientation.signs box11109_9_gram0_right 0 0 4 5 (114872357371953) false = box11109_9_gram2_left := by decide +kernel

private def box11109_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram0_right 0 0 4 5 (114872357371953) true).map Grid.toRows)
private def box11109_9_gram2_right : Option (Grid 12) := box11109_9_gram2_rightRows.map Grid.ofRows
private theorem box11109_9_gram2_right_eq : splitChild? row11109Orientation.signs box11109_9_gram0_right 0 0 4 5 (114872357371953) true = box11109_9_gram2_right := by decide +kernel

private theorem box11109_9_gram3_run : box11109_9_gram2_left.bind (run row11109Orientation.signs 0 0x0) = box11109_9_gram2_left :=
  run_from_zero row11109Orientation.signs 0 box11109_9_gram2_left

private def box11109_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram2_left 0 0 5 9 (-69358615698396) false).map Grid.toRows)
private def box11109_9_gram3_left : Option (Grid 12) := box11109_9_gram3_leftRows.map Grid.ofRows
private theorem box11109_9_gram3_left_eq : splitChild? row11109Orientation.signs box11109_9_gram2_left 0 0 5 9 (-69358615698396) false = box11109_9_gram3_left := by decide +kernel

private def box11109_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram2_left 0 0 5 9 (-69358615698396) true).map Grid.toRows)
private def box11109_9_gram3_right : Option (Grid 12) := box11109_9_gram3_rightRows.map Grid.ofRows
private theorem box11109_9_gram3_right_eq : splitChild? row11109Orientation.signs box11109_9_gram2_left 0 0 5 9 (-69358615698396) true = box11109_9_gram3_right := by decide +kernel

private def box11109_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram3_left.bind (run row11109Orientation.signs 1 0x98b5))).map Grid.toRows)
private def box11109_9_gram4_run0 : Option (Grid 12) := box11109_9_gram4_run0Rows.map Grid.ofRows
private theorem box11109_9_gram4_run0_eq : (box11109_9_gram3_left.bind (run row11109Orientation.signs 1 0x98b5)) = box11109_9_gram4_run0 := by decide +kernel

private theorem box11109_9_gram4_run : box11109_9_gram3_left.bind (run row11109Orientation.signs 1 0x98b5) = box11109_9_gram4_run0 :=
  box11109_9_gram4_run0_eq

private def box11109_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram4_run0 0 0 4 5 (69094882116933) false).map Grid.toRows)
private def box11109_9_gram4_left : Option (Grid 12) := box11109_9_gram4_leftRows.map Grid.ofRows
private theorem box11109_9_gram4_left_eq : splitChild? row11109Orientation.signs box11109_9_gram4_run0 0 0 4 5 (69094882116933) false = box11109_9_gram4_left := by decide +kernel

private def box11109_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram4_run0 0 0 4 5 (69094882116933) true).map Grid.toRows)
private def box11109_9_gram4_right : Option (Grid 12) := box11109_9_gram4_rightRows.map Grid.ofRows
private theorem box11109_9_gram4_right_eq : splitChild? row11109Orientation.signs box11109_9_gram4_run0 0 0 4 5 (69094882116933) true = box11109_9_gram4_right := by decide +kernel

private def box11109_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram4_left.bind (run row11109Orientation.signs 2 0x869484a5))).map Grid.toRows)
private def box11109_9_gram5_run0 : Option (Grid 12) := box11109_9_gram5_run0Rows.map Grid.ofRows
private theorem box11109_9_gram5_run0_eq : (box11109_9_gram4_left.bind (run row11109Orientation.signs 2 0x869484a5)) = box11109_9_gram5_run0 := by decide +kernel

private theorem box11109_9_gram5_run : box11109_9_gram4_left.bind (run row11109Orientation.signs 2 0x869484a5) = box11109_9_gram5_run0 :=
  box11109_9_gram5_run0_eq

private def box11109_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram5_run0 0 0 5 9 (-92379220116637) false).map Grid.toRows)
private def box11109_9_gram5_left : Option (Grid 12) := box11109_9_gram5_leftRows.map Grid.ofRows
private theorem box11109_9_gram5_left_eq : splitChild? row11109Orientation.signs box11109_9_gram5_run0 0 0 5 9 (-92379220116637) false = box11109_9_gram5_left := by decide +kernel

private def box11109_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram5_run0 0 0 5 9 (-92379220116637) true).map Grid.toRows)
private def box11109_9_gram5_right : Option (Grid 12) := box11109_9_gram5_rightRows.map Grid.ofRows
private theorem box11109_9_gram5_right_eq : splitChild? row11109Orientation.signs box11109_9_gram5_run0 0 0 5 9 (-92379220116637) true = box11109_9_gram5_right := by decide +kernel

private def box11109_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram5_left.bind (run row11109Orientation.signs 14 0xa987a89686a5a8958795869586946594a65475a995b8759698b56594))).map Grid.toRows)
private def box11109_9_gram6_run0 : Option (Grid 12) := box11109_9_gram6_run0Rows.map Grid.ofRows
private theorem box11109_9_gram6_run0_eq : (box11109_9_gram5_left.bind (run row11109Orientation.signs 14 0xa987a89686a5a8958795869586946594a65475a995b8759698b56594)) = box11109_9_gram6_run0 := by decide +kernel

private theorem box11109_9_gram6_run : box11109_9_gram5_left.bind (run row11109Orientation.signs 14 0xa987a89686a5a8958795869586946594a65475a995b8759698b56594) = box11109_9_gram6_run0 :=
  box11109_9_gram6_run0_eq

def box11109_9_gram6 : Tree 12 := .close 14 0xa987a89686a5a8958795869586946594a65475a995b8759698b56594
private theorem box11109_9_gram6_checked : box11109_9_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11109_9_gram6_run (by decide +kernel)

private def box11109_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram5_right.bind (run row11109Orientation.signs 6 0x4298928686a584a5a8956594))).map Grid.toRows)
private def box11109_9_gram7_run0 : Option (Grid 12) := box11109_9_gram7_run0Rows.map Grid.ofRows
private theorem box11109_9_gram7_run0_eq : (box11109_9_gram5_right.bind (run row11109Orientation.signs 6 0x4298928686a584a5a8956594)) = box11109_9_gram7_run0 := by decide +kernel

private theorem box11109_9_gram7_run : box11109_9_gram5_right.bind (run row11109Orientation.signs 6 0x4298928686a584a5a8956594) = box11109_9_gram7_run0 :=
  box11109_9_gram7_run0_eq

def box11109_9_gram7 : Tree 12 := .close 6 0x4298928686a584a5a8956594
private theorem box11109_9_gram7_checked : box11109_9_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11109_9_gram7_run (by decide +kernel)

def box11109_9_gram5 : Tree 12 := .split 2 0x869484a5 5 9 (-92379220116637) box11109_9_gram6 box11109_9_gram7
private theorem box11109_9_gram5_checked : box11109_9_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11109_9_gram5_run box11109_9_gram5_left_eq box11109_9_gram5_right_eq box11109_9_gram6_checked box11109_9_gram7_checked

private def box11109_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042))).map Grid.toRows)
private def box11109_9_gram8_run0 : Option (Grid 12) := box11109_9_gram8_run0Rows.map Grid.ofRows
private theorem box11109_9_gram8_run0_eq : (box11109_9_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042)) = box11109_9_gram8_run0 := by decide +kernel

private theorem box11109_9_gram8_run : box11109_9_gram4_right.bind (run row11109Orientation.signs 6 0x928484a5a852a25484525042) = box11109_9_gram8_run0 :=
  box11109_9_gram8_run0_eq

private def box11109_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram8_run0 0 0 5 9 (-92379220116637) false).map Grid.toRows)
private def box11109_9_gram8_left : Option (Grid 12) := box11109_9_gram8_leftRows.map Grid.ofRows
private theorem box11109_9_gram8_left_eq : splitChild? row11109Orientation.signs box11109_9_gram8_run0 0 0 5 9 (-92379220116637) false = box11109_9_gram8_left := by decide +kernel

private def box11109_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_9_gram8_run0 0 0 5 9 (-92379220116637) true).map Grid.toRows)
private def box11109_9_gram8_right : Option (Grid 12) := box11109_9_gram8_rightRows.map Grid.ofRows
private theorem box11109_9_gram8_right_eq : splitChild? row11109Orientation.signs box11109_9_gram8_run0 0 0 5 9 (-92379220116637) true = box11109_9_gram8_right := by decide +kernel

private def box11109_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram8_left.bind (run row11109Orientation.signs 9 0xa098a097a89590844021709898b590829052))).map Grid.toRows)
private def box11109_9_gram9_run0 : Option (Grid 12) := box11109_9_gram9_run0Rows.map Grid.ofRows
private theorem box11109_9_gram9_run0_eq : (box11109_9_gram8_left.bind (run row11109Orientation.signs 9 0xa098a097a89590844021709898b590829052)) = box11109_9_gram9_run0 := by decide +kernel

private theorem box11109_9_gram9_run : box11109_9_gram8_left.bind (run row11109Orientation.signs 9 0xa098a097a89590844021709898b590829052) = box11109_9_gram9_run0 :=
  box11109_9_gram9_run0_eq

def box11109_9_gram9 : Tree 12 := .close 9 0xa098a097a89590844021709898b590829052
private theorem box11109_9_gram9_checked : box11109_9_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11109_9_gram9_run (by decide +kernel)

private def box11109_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram8_right.bind (run row11109Orientation.signs 4 0x82a998b582a5a895))).map Grid.toRows)
private def box11109_9_gram10_run0 : Option (Grid 12) := box11109_9_gram10_run0Rows.map Grid.ofRows
private theorem box11109_9_gram10_run0_eq : (box11109_9_gram8_right.bind (run row11109Orientation.signs 4 0x82a998b582a5a895)) = box11109_9_gram10_run0 := by decide +kernel

private theorem box11109_9_gram10_run : box11109_9_gram8_right.bind (run row11109Orientation.signs 4 0x82a998b582a5a895) = box11109_9_gram10_run0 :=
  box11109_9_gram10_run0_eq

def box11109_9_gram10 : Tree 12 := .close 4 0x82a998b582a5a895
private theorem box11109_9_gram10_checked : box11109_9_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11109_9_gram10_run (by decide +kernel)

def box11109_9_gram8 : Tree 12 := .split 6 0x928484a5a852a25484525042 5 9 (-92379220116637) box11109_9_gram9 box11109_9_gram10
private theorem box11109_9_gram8_checked : box11109_9_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11109_9_gram8_run box11109_9_gram8_left_eq box11109_9_gram8_right_eq box11109_9_gram9_checked box11109_9_gram10_checked

def box11109_9_gram4 : Tree 12 := .split 1 0x98b5 4 5 (69094882116933) box11109_9_gram5 box11109_9_gram8
private theorem box11109_9_gram4_checked : box11109_9_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_9_gram4_run box11109_9_gram4_left_eq box11109_9_gram4_right_eq box11109_9_gram5_checked box11109_9_gram8_checked

private def box11109_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram3_right.bind (run row11109Orientation.signs 15 0xa065a694659495b8a69798b598a5a985a8b995b898a5a875879575a998b5))).map Grid.toRows)
private def box11109_9_gram11_run0 : Option (Grid 12) := box11109_9_gram11_run0Rows.map Grid.ofRows
private theorem box11109_9_gram11_run0_eq : (box11109_9_gram3_right.bind (run row11109Orientation.signs 15 0xa065a694659495b8a69798b598a5a985a8b995b898a5a875879575a998b5)) = box11109_9_gram11_run0 := by decide +kernel

private theorem box11109_9_gram11_run : box11109_9_gram3_right.bind (run row11109Orientation.signs 15 0xa065a694659495b8a69798b598a5a985a8b995b898a5a875879575a998b5) = box11109_9_gram11_run0 :=
  box11109_9_gram11_run0_eq

def box11109_9_gram11 : Tree 12 := .close 15 0xa065a694659495b8a69798b598a5a985a8b995b898a5a875879575a998b5
private theorem box11109_9_gram11_checked : box11109_9_gram11.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11109_9_gram11_run (by decide +kernel)

def box11109_9_gram3 : Tree 12 := .split 0 0x0 5 9 (-69358615698396) box11109_9_gram4 box11109_9_gram11
private theorem box11109_9_gram3_checked : box11109_9_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11109_9_gram3_run box11109_9_gram3_left_eq box11109_9_gram3_right_eq box11109_9_gram4_checked box11109_9_gram11_checked

private def box11109_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_9_gram2_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_9_gram12_run0 : Option (Grid 12) := box11109_9_gram12_run0Rows.map Grid.ofRows
private theorem box11109_9_gram12_run0_eq : (box11109_9_gram2_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_9_gram12_run0 := by decide +kernel

private theorem box11109_9_gram12_run : box11109_9_gram2_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_9_gram12_run0 :=
  box11109_9_gram12_run0_eq

def box11109_9_gram12 : Tree 12 := .close 1 0x42a5
private theorem box11109_9_gram12_checked : box11109_9_gram12.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11109_9_gram12_run (by decide +kernel)

def box11109_9_gram2 : Tree 12 := .split 0 0x0 4 5 (114872357371953) box11109_9_gram3 box11109_9_gram12
private theorem box11109_9_gram2_checked : box11109_9_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11109_9_gram2_run box11109_9_gram2_left_eq box11109_9_gram2_right_eq box11109_9_gram3_checked box11109_9_gram12_checked

def box11109_9_gram0 : Tree 12 := .split 3 0xa6978452a042 5 9 (-115399824534878) box11109_9_gram1 box11109_9_gram2
private theorem box11109_9_gram0_checked : box11109_9_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_9_start = true :=
  Tree.checkToFrom_split_eq box11109_9_gram0_run box11109_9_gram0_left_eq box11109_9_gram0_right_eq box11109_9_gram1_checked box11109_9_gram2_checked

def box11109_9 : CoherenceTree 12 := .box box11109_9_gram0

theorem box11109_9_checked : box11109_9.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11109_9_gram0)
    box11109_9_start_eq box11109_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
