module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11136_11_start : Option (Grid 12) := box11136_11_startRows.map Grid.ofRows
private theorem box11136_11_start_eq : (some (angleStart row11136Pattern row11136Cuts (208959985835573, 209329421742506))) = box11136_11_start := by decide +kernel

private def box11136_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_start.bind (run row11136Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box11136_11_gram0_run0 : Option (Grid 12) := box11136_11_gram0_run0Rows.map Grid.ofRows
private theorem box11136_11_gram0_run0_eq : (box11136_11_start.bind (run row11136Orientation.signs 1 0x86b9)) = box11136_11_gram0_run0 := by decide +kernel

private theorem box11136_11_gram0_run : box11136_11_start.bind (run row11136Orientation.signs 1 0x86b9) = box11136_11_gram0_run0 :=
  box11136_11_gram0_run0_eq

private def box11136_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram0_run0 0 0 4 7 (-139581630548460) false).map Grid.toRows)
private def box11136_11_gram0_left : Option (Grid 12) := box11136_11_gram0_leftRows.map Grid.ofRows
private theorem box11136_11_gram0_left_eq : splitChild? row11136Orientation.signs box11136_11_gram0_run0 0 0 4 7 (-139581630548460) false = box11136_11_gram0_left := by decide +kernel

private def box11136_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram0_run0 0 0 4 7 (-139581630548460) true).map Grid.toRows)
private def box11136_11_gram0_right : Option (Grid 12) := box11136_11_gram0_rightRows.map Grid.ofRows
private theorem box11136_11_gram0_right_eq : splitChild? row11136Orientation.signs box11136_11_gram0_run0 0 0 4 7 (-139581630548460) true = box11136_11_gram0_right := by decide +kernel

private theorem box11136_11_gram1_run : box11136_11_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_11_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_11_gram0_left

private def box11136_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram0_left 0 0 4 7 (-174455526145483) false).map Grid.toRows)
private def box11136_11_gram1_left : Option (Grid 12) := box11136_11_gram1_leftRows.map Grid.ofRows
private theorem box11136_11_gram1_left_eq : splitChild? row11136Orientation.signs box11136_11_gram0_left 0 0 4 7 (-174455526145483) false = box11136_11_gram1_left := by decide +kernel

private def box11136_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram0_left 0 0 4 7 (-174455526145483) true).map Grid.toRows)
private def box11136_11_gram1_right : Option (Grid 12) := box11136_11_gram1_rightRows.map Grid.ofRows
private theorem box11136_11_gram1_right_eq : splitChild? row11136Orientation.signs box11136_11_gram0_left 0 0 4 7 (-174455526145483) true = box11136_11_gram1_right := by decide +kernel

private def box11136_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram1_left.bind (run row11136Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11136_11_gram2_run0 : Option (Grid 12) := box11136_11_gram2_run0Rows.map Grid.ofRows
private theorem box11136_11_gram2_run0_eq : (box11136_11_gram1_left.bind (run row11136Orientation.signs 1 0x7041)) = box11136_11_gram2_run0 := by decide +kernel

private theorem box11136_11_gram2_run : box11136_11_gram1_left.bind (run row11136Orientation.signs 1 0x7041) = box11136_11_gram2_run0 :=
  box11136_11_gram2_run0_eq

def box11136_11_gram2 : Tree 12 := .close 1 0x7041
private theorem box11136_11_gram2_checked : box11136_11_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_11_gram2_run (by decide +kernel)

private def box11136_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram1_right.bind (run row11136Orientation.signs 4 0x32102140403143b7))).map Grid.toRows)
private def box11136_11_gram3_run0 : Option (Grid 12) := box11136_11_gram3_run0Rows.map Grid.ofRows
private theorem box11136_11_gram3_run0_eq : (box11136_11_gram1_right.bind (run row11136Orientation.signs 4 0x32102140403143b7)) = box11136_11_gram3_run0 := by decide +kernel

private theorem box11136_11_gram3_run : box11136_11_gram1_right.bind (run row11136Orientation.signs 4 0x32102140403143b7) = box11136_11_gram3_run0 :=
  box11136_11_gram3_run0_eq

private def box11136_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram3_run0 0 0 4 7 (-157018578346972) false).map Grid.toRows)
private def box11136_11_gram3_left : Option (Grid 12) := box11136_11_gram3_leftRows.map Grid.ofRows
private theorem box11136_11_gram3_left_eq : splitChild? row11136Orientation.signs box11136_11_gram3_run0 0 0 4 7 (-157018578346972) false = box11136_11_gram3_left := by decide +kernel

private def box11136_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram3_run0 0 0 4 7 (-157018578346972) true).map Grid.toRows)
private def box11136_11_gram3_right : Option (Grid 12) := box11136_11_gram3_rightRows.map Grid.ofRows
private theorem box11136_11_gram3_right_eq : splitChild? row11136Orientation.signs box11136_11_gram3_run0 0 0 4 7 (-157018578346972) true = box11136_11_gram3_right := by decide +kernel

private def box11136_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram3_left.bind (run row11136Orientation.signs 20 0xb4535362326163ba53bab39843b7b9a765a7b4a754a763a46194a974a674b3749374537491749764))).map Grid.toRows)
private def box11136_11_gram4_run0 : Option (Grid 12) := box11136_11_gram4_run0Rows.map Grid.ofRows
private theorem box11136_11_gram4_run0_eq : (box11136_11_gram3_left.bind (run row11136Orientation.signs 20 0xb4535362326163ba53bab39843b7b9a765a7b4a754a763a46194a974a674b3749374537491749764)) = box11136_11_gram4_run0 := by decide +kernel

private theorem box11136_11_gram4_run : box11136_11_gram3_left.bind (run row11136Orientation.signs 20 0xb4535362326163ba53bab39843b7b9a765a7b4a754a763a46194a974a674b3749374537491749764) = box11136_11_gram4_run0 :=
  box11136_11_gram4_run0_eq

def box11136_11_gram4 : Tree 12 := .close 20 0xb4535362326163ba53bab39843b7b9a765a7b4a754a763a46194a974a674b3749374537491749764
private theorem box11136_11_gram4_checked : box11136_11_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_11_gram4_run (by decide +kernel)

private def box11136_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram3_right.bind (run row11136Orientation.signs 15 0x64b9b698b9868694b964b69884b68496b96486a9b6a7b4a7a974a6749764))).map Grid.toRows)
private def box11136_11_gram5_run0 : Option (Grid 12) := box11136_11_gram5_run0Rows.map Grid.ofRows
private theorem box11136_11_gram5_run0_eq : (box11136_11_gram3_right.bind (run row11136Orientation.signs 15 0x64b9b698b9868694b964b69884b68496b96486a9b6a7b4a7a974a6749764)) = box11136_11_gram5_run0 := by decide +kernel

private theorem box11136_11_gram5_run : box11136_11_gram3_right.bind (run row11136Orientation.signs 15 0x64b9b698b9868694b964b69884b68496b96486a9b6a7b4a7a974a6749764) = box11136_11_gram5_run0 :=
  box11136_11_gram5_run0_eq

def box11136_11_gram5 : Tree 12 := .close 15 0x64b9b698b9868694b964b69884b68496b96486a9b6a7b4a7a974a6749764
private theorem box11136_11_gram5_checked : box11136_11_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_11_gram5_run (by decide +kernel)

def box11136_11_gram3 : Tree 12 := .split 4 0x32102140403143b7 4 7 (-157018578346972) box11136_11_gram4 box11136_11_gram5
private theorem box11136_11_gram3_checked : box11136_11_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_11_gram3_run box11136_11_gram3_left_eq box11136_11_gram3_right_eq box11136_11_gram4_checked box11136_11_gram5_checked

def box11136_11_gram1 : Tree 12 := .split 0 0x0 4 7 (-174455526145483) box11136_11_gram2 box11136_11_gram3
private theorem box11136_11_gram1_checked : box11136_11_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_11_gram1_run box11136_11_gram1_left_eq box11136_11_gram1_right_eq box11136_11_gram2_checked box11136_11_gram3_checked

private def box11136_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram0_right.bind (run row11136Orientation.signs 13 0x7465a96454a7a675746565a754a7a67486b97465b96454a75476))).map Grid.toRows)
private def box11136_11_gram6_run0 : Option (Grid 12) := box11136_11_gram6_run0Rows.map Grid.ofRows
private theorem box11136_11_gram6_run0_eq : (box11136_11_gram0_right.bind (run row11136Orientation.signs 13 0x7465a96454a7a675746565a754a7a67486b97465b96454a75476)) = box11136_11_gram6_run0 := by decide +kernel

private theorem box11136_11_gram6_run : box11136_11_gram0_right.bind (run row11136Orientation.signs 13 0x7465a96454a7a675746565a754a7a67486b97465b96454a75476) = box11136_11_gram6_run0 :=
  box11136_11_gram6_run0_eq

private def box11136_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram6_run0 0 0 4 7 (-109692501594972) false).map Grid.toRows)
private def box11136_11_gram6_left : Option (Grid 12) := box11136_11_gram6_leftRows.map Grid.ofRows
private theorem box11136_11_gram6_left_eq : splitChild? row11136Orientation.signs box11136_11_gram6_run0 0 0 4 7 (-109692501594972) false = box11136_11_gram6_left := by decide +kernel

private def box11136_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_11_gram6_run0 0 0 4 7 (-109692501594972) true).map Grid.toRows)
private def box11136_11_gram6_right : Option (Grid 12) := box11136_11_gram6_rightRows.map Grid.ofRows
private theorem box11136_11_gram6_right_eq : splitChild? row11136Orientation.signs box11136_11_gram6_run0 0 0 4 7 (-109692501594972) true = box11136_11_gram6_right := by decide +kernel

private def box11136_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram6_left.bind (run row11136Orientation.signs 27 0x64b9b698b4a774b6b496b986b96486b9b698b9868694b964b69884b68496b96486a9b698a675b964a964b698b9a765a7b4a7a6749764))).map Grid.toRows)
private def box11136_11_gram7_run0 : Option (Grid 12) := box11136_11_gram7_run0Rows.map Grid.ofRows
private theorem box11136_11_gram7_run0_eq : (box11136_11_gram6_left.bind (run row11136Orientation.signs 27 0x64b9b698b4a774b6b496b986b96486b9b698b9868694b964b69884b68496b96486a9b698a675b964a964b698b9a765a7b4a7a6749764)) = box11136_11_gram7_run0 := by decide +kernel

private theorem box11136_11_gram7_run : box11136_11_gram6_left.bind (run row11136Orientation.signs 27 0x64b9b698b4a774b6b496b986b96486b9b698b9868694b964b69884b68496b96486a9b698a675b964a964b698b9a765a7b4a7a6749764) = box11136_11_gram7_run0 :=
  box11136_11_gram7_run0_eq

def box11136_11_gram7 : Tree 12 := .close 27 0x64b9b698b4a774b6b496b986b96486b9b698b9868694b964b69884b68496b96486a9b698a675b964a964b698b9a765a7b4a7a6749764
private theorem box11136_11_gram7_checked : box11136_11_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_11_gram7_run (by decide +kernel)

private def box11136_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_11_gram6_right.bind (run row11136Orientation.signs 13 0xb764b698b9a7b6a774a5b47597a4a96454a75476a67565a4a674))).map Grid.toRows)
private def box11136_11_gram8_run0 : Option (Grid 12) := box11136_11_gram8_run0Rows.map Grid.ofRows
private theorem box11136_11_gram8_run0_eq : (box11136_11_gram6_right.bind (run row11136Orientation.signs 13 0xb764b698b9a7b6a774a5b47597a4a96454a75476a67565a4a674)) = box11136_11_gram8_run0 := by decide +kernel

private theorem box11136_11_gram8_run : box11136_11_gram6_right.bind (run row11136Orientation.signs 13 0xb764b698b9a7b6a774a5b47597a4a96454a75476a67565a4a674) = box11136_11_gram8_run0 :=
  box11136_11_gram8_run0_eq

def box11136_11_gram8 : Tree 12 := .close 13 0xb764b698b9a7b6a774a5b47597a4a96454a75476a67565a4a674
private theorem box11136_11_gram8_checked : box11136_11_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_11_gram8_run (by decide +kernel)

def box11136_11_gram6 : Tree 12 := .split 13 0x7465a96454a7a675746565a754a7a67486b97465b96454a75476 4 7 (-109692501594972) box11136_11_gram7 box11136_11_gram8
private theorem box11136_11_gram6_checked : box11136_11_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_11_gram6_run box11136_11_gram6_left_eq box11136_11_gram6_right_eq box11136_11_gram7_checked box11136_11_gram8_checked

def box11136_11_gram0 : Tree 12 := .split 1 0x86b9 4 7 (-139581630548460) box11136_11_gram1 box11136_11_gram6
private theorem box11136_11_gram0_checked : box11136_11_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_11_start = true :=
  Tree.checkToFrom_split_eq box11136_11_gram0_run box11136_11_gram0_left_eq box11136_11_gram0_right_eq box11136_11_gram1_checked box11136_11_gram6_checked

def box11136_11 : CoherenceTree 12 := .box box11136_11_gram0

theorem box11136_11_checked : box11136_11.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11136_11_gram0)
    box11136_11_start_eq box11136_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
