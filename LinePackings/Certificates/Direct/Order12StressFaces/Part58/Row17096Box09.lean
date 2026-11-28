module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17096_9_start : Option (Grid 12) := box17096_9_startRows.map Grid.ofRows
private theorem box17096_9_start_eq : (some (angleStart row17096Pattern row17096Cuts (207851678114774, 208221114021707))) = box17096_9_start := by decide +kernel

private def box17096_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142))).map Grid.toRows)
private def box17096_9_gram0_run0 : Option (Grid 12) := box17096_9_gram0_run0Rows.map Grid.ofRows
private theorem box17096_9_gram0_run0_eq : (box17096_9_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142)) = box17096_9_gram0_run0 := by decide +kernel

private theorem box17096_9_gram0_run : box17096_9_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142) = box17096_9_gram0_run0 :=
  box17096_9_gram0_run0_eq

private def box17096_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram0_run0 0 0 2 9 (-131280148111517) false).map Grid.toRows)
private def box17096_9_gram0_left : Option (Grid 12) := box17096_9_gram0_leftRows.map Grid.ofRows
private theorem box17096_9_gram0_left_eq : splitChild? row17096Orientation.signs box17096_9_gram0_run0 0 0 2 9 (-131280148111517) false = box17096_9_gram0_left := by decide +kernel

private def box17096_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram0_run0 0 0 2 9 (-131280148111517) true).map Grid.toRows)
private def box17096_9_gram0_right : Option (Grid 12) := box17096_9_gram0_rightRows.map Grid.ofRows
private theorem box17096_9_gram0_right_eq : splitChild? row17096Orientation.signs box17096_9_gram0_run0 0 0 2 9 (-131280148111517) true = box17096_9_gram0_right := by decide +kernel

private def box17096_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram0_left.bind (run row17096Orientation.signs 1 0x9832))).map Grid.toRows)
private def box17096_9_gram1_run0 : Option (Grid 12) := box17096_9_gram1_run0Rows.map Grid.ofRows
private theorem box17096_9_gram1_run0_eq : (box17096_9_gram0_left.bind (run row17096Orientation.signs 1 0x9832)) = box17096_9_gram1_run0 := by decide +kernel

private theorem box17096_9_gram1_run : box17096_9_gram0_left.bind (run row17096Orientation.signs 1 0x9832) = box17096_9_gram1_run0 :=
  box17096_9_gram1_run0_eq

private def box17096_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram1_run0 0 0 2 9 (-169750631066612) false).map Grid.toRows)
private def box17096_9_gram1_left : Option (Grid 12) := box17096_9_gram1_leftRows.map Grid.ofRows
private theorem box17096_9_gram1_left_eq : splitChild? row17096Orientation.signs box17096_9_gram1_run0 0 0 2 9 (-169750631066612) false = box17096_9_gram1_left := by decide +kernel

private def box17096_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram1_run0 0 0 2 9 (-169750631066612) true).map Grid.toRows)
private def box17096_9_gram1_right : Option (Grid 12) := box17096_9_gram1_rightRows.map Grid.ofRows
private theorem box17096_9_gram1_right_eq : splitChild? row17096Orientation.signs box17096_9_gram1_run0 0 0 2 9 (-169750631066612) true = box17096_9_gram1_right := by decide +kernel

private def box17096_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram1_left.bind (run row17096Orientation.signs 5 0x92b6b295b985b2939832))).map Grid.toRows)
private def box17096_9_gram2_run0 : Option (Grid 12) := box17096_9_gram2_run0Rows.map Grid.ofRows
private theorem box17096_9_gram2_run0_eq : (box17096_9_gram1_left.bind (run row17096Orientation.signs 5 0x92b6b295b985b2939832)) = box17096_9_gram2_run0 := by decide +kernel

private theorem box17096_9_gram2_run : box17096_9_gram1_left.bind (run row17096Orientation.signs 5 0x92b6b295b985b2939832) = box17096_9_gram2_run0 :=
  box17096_9_gram2_run0_eq

def box17096_9_gram2 : Tree 12 := .close 5 0x92b6b295b985b2939832
private theorem box17096_9_gram2_checked : box17096_9_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_9_gram2_run (by decide +kernel)

private def box17096_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram1_right.bind (run row17096Orientation.signs 13 0x73b9a672b7a8a28787a2a2878795756232b9b796829565929762))).map Grid.toRows)
private def box17096_9_gram3_run0 : Option (Grid 12) := box17096_9_gram3_run0Rows.map Grid.ofRows
private theorem box17096_9_gram3_run0_eq : (box17096_9_gram1_right.bind (run row17096Orientation.signs 13 0x73b9a672b7a8a28787a2a2878795756232b9b796829565929762)) = box17096_9_gram3_run0 := by decide +kernel

private theorem box17096_9_gram3_run : box17096_9_gram1_right.bind (run row17096Orientation.signs 13 0x73b9a672b7a8a28787a2a2878795756232b9b796829565929762) = box17096_9_gram3_run0 :=
  box17096_9_gram3_run0_eq

private def box17096_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram3_run0 0 0 2 3 (62134102378217) false).map Grid.toRows)
private def box17096_9_gram3_left : Option (Grid 12) := box17096_9_gram3_leftRows.map Grid.ofRows
private theorem box17096_9_gram3_left_eq : splitChild? row17096Orientation.signs box17096_9_gram3_run0 0 0 2 3 (62134102378217) false = box17096_9_gram3_left := by decide +kernel

private def box17096_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram3_run0 0 0 2 3 (62134102378217) true).map Grid.toRows)
private def box17096_9_gram3_right : Option (Grid 12) := box17096_9_gram3_rightRows.map Grid.ofRows
private theorem box17096_9_gram3_right_eq : splitChild? row17096Orientation.signs box17096_9_gram3_run0 0 0 2 3 (62134102378217) true = box17096_9_gram3_right := by decide +kernel

private def box17096_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram3_left.bind (run row17096Orientation.signs 28 0xa675a6727562a65265a7a276a672a652a67165a7a27671a5a6727562a67165a7a28771a5879587a2a672756265a7a276a67171a571322130))).map Grid.toRows)
private def box17096_9_gram4_run0 : Option (Grid 12) := box17096_9_gram4_run0Rows.map Grid.ofRows
private theorem box17096_9_gram4_run0_eq : (box17096_9_gram3_left.bind (run row17096Orientation.signs 28 0xa675a6727562a65265a7a276a672a652a67165a7a27671a5a6727562a67165a7a28771a5879587a2a672756265a7a276a67171a571322130)) = box17096_9_gram4_run0 := by decide +kernel

private theorem box17096_9_gram4_run : box17096_9_gram3_left.bind (run row17096Orientation.signs 28 0xa675a6727562a65265a7a276a672a652a67165a7a27671a5a6727562a67165a7a28771a5879587a2a672756265a7a276a67171a571322130) = box17096_9_gram4_run0 :=
  box17096_9_gram4_run0_eq

def box17096_9_gram4 : Tree 12 := .close 28 0xa675a6727562a65265a7a276a672a652a67165a7a27671a5a6727562a67165a7a28771a5879587a2a672756265a7a276a67171a571322130
private theorem box17096_9_gram4_checked : box17096_9_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box17096_9_gram4_run (by decide +kernel)

private def box17096_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram3_right.bind (run row17096Orientation.signs 8 0xa295a264a983a6729832a281a3212130))).map Grid.toRows)
private def box17096_9_gram5_run0 : Option (Grid 12) := box17096_9_gram5_run0Rows.map Grid.ofRows
private theorem box17096_9_gram5_run0_eq : (box17096_9_gram3_right.bind (run row17096Orientation.signs 8 0xa295a264a983a6729832a281a3212130)) = box17096_9_gram5_run0 := by decide +kernel

private theorem box17096_9_gram5_run : box17096_9_gram3_right.bind (run row17096Orientation.signs 8 0xa295a264a983a6729832a281a3212130) = box17096_9_gram5_run0 :=
  box17096_9_gram5_run0_eq

def box17096_9_gram5 : Tree 12 := .close 8 0xa295a264a983a6729832a281a3212130
private theorem box17096_9_gram5_checked : box17096_9_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box17096_9_gram5_run (by decide +kernel)

def box17096_9_gram3 : Tree 12 := .split 13 0x73b9a672b7a8a28787a2a2878795756232b9b796829565929762 2 3 (62134102378217) box17096_9_gram4 box17096_9_gram5
private theorem box17096_9_gram3_checked : box17096_9_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17096_9_gram3_run box17096_9_gram3_left_eq box17096_9_gram3_right_eq box17096_9_gram4_checked box17096_9_gram5_checked

def box17096_9_gram1 : Tree 12 := .split 1 0x9832 2 9 (-169750631066612) box17096_9_gram2 box17096_9_gram3
private theorem box17096_9_gram1_checked : box17096_9_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_9_gram1_run box17096_9_gram1_left_eq box17096_9_gram1_right_eq box17096_9_gram2_checked box17096_9_gram3_checked

private def box17096_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452))).map Grid.toRows)
private def box17096_9_gram6_run0 : Option (Grid 12) := box17096_9_gram6_run0Rows.map Grid.ofRows
private theorem box17096_9_gram6_run0_eq : (box17096_9_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452)) = box17096_9_gram6_run0 := by decide +kernel

private theorem box17096_9_gram6_run : box17096_9_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452) = box17096_9_gram6_run0 :=
  box17096_9_gram6_run0_eq

private def box17096_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram6_run0 0 0 2 3 (82623927675345) false).map Grid.toRows)
private def box17096_9_gram6_left : Option (Grid 12) := box17096_9_gram6_leftRows.map Grid.ofRows
private theorem box17096_9_gram6_left_eq : splitChild? row17096Orientation.signs box17096_9_gram6_run0 0 0 2 3 (82623927675345) false = box17096_9_gram6_left := by decide +kernel

private def box17096_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram6_run0 0 0 2 3 (82623927675345) true).map Grid.toRows)
private def box17096_9_gram6_right : Option (Grid 12) := box17096_9_gram6_rightRows.map Grid.ofRows
private theorem box17096_9_gram6_right_eq : splitChild? row17096Orientation.signs box17096_9_gram6_run0 0 0 2 3 (82623927675345) true = box17096_9_gram6_right := by decide +kernel

private theorem box17096_9_gram7_run : box17096_9_gram6_left.bind (run row17096Orientation.signs 0 0x0) = box17096_9_gram6_left :=
  run_from_zero row17096Orientation.signs 0 box17096_9_gram6_left

private def box17096_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram6_left 0 0 2 9 (-94105103525032) false).map Grid.toRows)
private def box17096_9_gram7_left : Option (Grid 12) := box17096_9_gram7_leftRows.map Grid.ofRows
private theorem box17096_9_gram7_left_eq : splitChild? row17096Orientation.signs box17096_9_gram6_left 0 0 2 9 (-94105103525032) false = box17096_9_gram7_left := by decide +kernel

private def box17096_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_9_gram6_left 0 0 2 9 (-94105103525032) true).map Grid.toRows)
private def box17096_9_gram7_right : Option (Grid 12) := box17096_9_gram7_rightRows.map Grid.ofRows
private theorem box17096_9_gram7_right_eq : splitChild? row17096Orientation.signs box17096_9_gram6_left 0 0 2 9 (-94105103525032) true = box17096_9_gram7_right := by decide +kernel

private def box17096_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492))).map Grid.toRows)
private def box17096_9_gram8_run0 : Option (Grid 12) := box17096_9_gram8_run0Rows.map Grid.ofRows
private theorem box17096_9_gram8_run0_eq : (box17096_9_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492)) = box17096_9_gram8_run0 := by decide +kernel

private theorem box17096_9_gram8_run : box17096_9_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492) = box17096_9_gram8_run0 :=
  box17096_9_gram8_run0_eq

def box17096_9_gram8 : Tree 12 := .close 5 0x42b554a7756265927492
private theorem box17096_9_gram8_checked : box17096_9_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17096_9_gram8_run (by decide +kernel)

private def box17096_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462))).map Grid.toRows)
private def box17096_9_gram9_run0 : Option (Grid 12) := box17096_9_gram9_run0Rows.map Grid.ofRows
private theorem box17096_9_gram9_run0_eq : (box17096_9_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462)) = box17096_9_gram9_run0 := by decide +kernel

private theorem box17096_9_gram9_run : box17096_9_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462) = box17096_9_gram9_run0 :=
  box17096_9_gram9_run0_eq

def box17096_9_gram9 : Tree 12 := .close 7 0x427642b574a5b295749254929462
private theorem box17096_9_gram9_checked : box17096_9_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17096_9_gram9_run (by decide +kernel)

def box17096_9_gram7 : Tree 12 := .split 0 0x0 2 9 (-94105103525032) box17096_9_gram8 box17096_9_gram9
private theorem box17096_9_gram7_checked : box17096_9_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17096_9_gram7_run box17096_9_gram7_left_eq box17096_9_gram7_right_eq box17096_9_gram8_checked box17096_9_gram9_checked

private def box17096_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_9_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130))).map Grid.toRows)
private def box17096_9_gram10_run0 : Option (Grid 12) := box17096_9_gram10_run0Rows.map Grid.ofRows
private theorem box17096_9_gram10_run0_eq : (box17096_9_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130)) = box17096_9_gram10_run0 := by decide +kernel

private theorem box17096_9_gram10_run : box17096_9_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130) = box17096_9_gram10_run0 :=
  box17096_9_gram10_run0_eq

def box17096_9_gram10 : Tree 12 := .close 5 0x62a7a642a28182302130
private theorem box17096_9_gram10_checked : box17096_9_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box17096_9_gram10_run (by decide +kernel)

def box17096_9_gram6 : Tree 12 := .split 3 0x3280b2959452 2 3 (82623927675345) box17096_9_gram7 box17096_9_gram10
private theorem box17096_9_gram6_checked : box17096_9_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_9_gram6_run box17096_9_gram6_left_eq box17096_9_gram6_right_eq box17096_9_gram7_checked box17096_9_gram10_checked

def box17096_9_gram0 : Tree 12 := .split 7 0xba81613063b951a87352b1425142 2 9 (-131280148111517) box17096_9_gram1 box17096_9_gram6
private theorem box17096_9_gram0_checked : box17096_9_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_9_start = true :=
  Tree.checkToFrom_split_eq box17096_9_gram0_run box17096_9_gram0_left_eq box17096_9_gram0_right_eq box17096_9_gram1_checked box17096_9_gram6_checked

def box17096_9 : CoherenceTree 12 := .box box17096_9_gram0

theorem box17096_9_checked : box17096_9.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17096_9_gram0)
    box17096_9_start_eq box17096_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
