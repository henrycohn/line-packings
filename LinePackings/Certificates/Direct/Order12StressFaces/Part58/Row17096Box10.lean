module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17096_10_start : Option (Grid 12) := box17096_10_startRows.map Grid.ofRows
private theorem box17096_10_start_eq : (some (angleStart row17096Pattern row17096Cuts (208221114021707, 208590549928640))) = box17096_10_start := by decide +kernel

private def box17096_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_start.bind (run row17096Orientation.signs 8 0x613063b951a892757382654251429460))).map Grid.toRows)
private def box17096_10_gram0_run0 : Option (Grid 12) := box17096_10_gram0_run0Rows.map Grid.ofRows
private theorem box17096_10_gram0_run0_eq : (box17096_10_start.bind (run row17096Orientation.signs 8 0x613063b951a892757382654251429460)) = box17096_10_gram0_run0 := by decide +kernel

private theorem box17096_10_gram0_run : box17096_10_start.bind (run row17096Orientation.signs 8 0x613063b951a892757382654251429460) = box17096_10_gram0_run0 :=
  box17096_10_gram0_run0_eq

private def box17096_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram0_run0 0 0 2 9 (-131919912123289) false).map Grid.toRows)
private def box17096_10_gram0_left : Option (Grid 12) := box17096_10_gram0_leftRows.map Grid.ofRows
private theorem box17096_10_gram0_left_eq : splitChild? row17096Orientation.signs box17096_10_gram0_run0 0 0 2 9 (-131919912123289) false = box17096_10_gram0_left := by decide +kernel

private def box17096_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram0_run0 0 0 2 9 (-131919912123289) true).map Grid.toRows)
private def box17096_10_gram0_right : Option (Grid 12) := box17096_10_gram0_rightRows.map Grid.ofRows
private theorem box17096_10_gram0_right_eq : splitChild? row17096Orientation.signs box17096_10_gram0_run0 0 0 2 9 (-131919912123289) true = box17096_10_gram0_right := by decide +kernel

private def box17096_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram0_left.bind (run row17096Orientation.signs 1 0x9832))).map Grid.toRows)
private def box17096_10_gram1_run0 : Option (Grid 12) := box17096_10_gram1_run0Rows.map Grid.ofRows
private theorem box17096_10_gram1_run0_eq : (box17096_10_gram0_left.bind (run row17096Orientation.signs 1 0x9832)) = box17096_10_gram1_run0 := by decide +kernel

private theorem box17096_10_gram1_run : box17096_10_gram0_left.bind (run row17096Orientation.signs 1 0x9832) = box17096_10_gram1_run0 :=
  box17096_10_gram1_run0_eq

private def box17096_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram1_run0 0 0 2 9 (-170255231025965) false).map Grid.toRows)
private def box17096_10_gram1_left : Option (Grid 12) := box17096_10_gram1_leftRows.map Grid.ofRows
private theorem box17096_10_gram1_left_eq : splitChild? row17096Orientation.signs box17096_10_gram1_run0 0 0 2 9 (-170255231025965) false = box17096_10_gram1_left := by decide +kernel

private def box17096_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram1_run0 0 0 2 9 (-170255231025965) true).map Grid.toRows)
private def box17096_10_gram1_right : Option (Grid 12) := box17096_10_gram1_rightRows.map Grid.ofRows
private theorem box17096_10_gram1_right_eq : splitChild? row17096Orientation.signs box17096_10_gram1_run0 0 0 2 9 (-170255231025965) true = box17096_10_gram1_right := by decide +kernel

private def box17096_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram1_left.bind (run row17096Orientation.signs 1 0x9120))).map Grid.toRows)
private def box17096_10_gram2_run0 : Option (Grid 12) := box17096_10_gram2_run0Rows.map Grid.ofRows
private theorem box17096_10_gram2_run0_eq : (box17096_10_gram1_left.bind (run row17096Orientation.signs 1 0x9120)) = box17096_10_gram2_run0 := by decide +kernel

private theorem box17096_10_gram2_run : box17096_10_gram1_left.bind (run row17096Orientation.signs 1 0x9120) = box17096_10_gram2_run0 :=
  box17096_10_gram2_run0_eq

def box17096_10_gram2 : Tree 12 := .close 1 0x9120
private theorem box17096_10_gram2_checked : box17096_10_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_10_gram2_run (by decide +kernel)

private def box17096_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram1_right.bind (run row17096Orientation.signs 24 0xa28787a2a67273b9b7a8a28787a2a28787a2ba81a287879587a27562b14232b9a287b796879586958295659297629452))).map Grid.toRows)
private def box17096_10_gram3_run0 : Option (Grid 12) := box17096_10_gram3_run0Rows.map Grid.ofRows
private theorem box17096_10_gram3_run0_eq : (box17096_10_gram1_right.bind (run row17096Orientation.signs 24 0xa28787a2a67273b9b7a8a28787a2a28787a2ba81a287879587a27562b14232b9a287b796879586958295659297629452)) = box17096_10_gram3_run0 := by decide +kernel

private theorem box17096_10_gram3_run : box17096_10_gram1_right.bind (run row17096Orientation.signs 24 0xa28787a2a67273b9b7a8a28787a2a28787a2ba81a287879587a27562b14232b9a287b796879586958295659297629452) = box17096_10_gram3_run0 :=
  box17096_10_gram3_run0_eq

private def box17096_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram3_run0 0 0 2 3 (62023071060220) false).map Grid.toRows)
private def box17096_10_gram3_left : Option (Grid 12) := box17096_10_gram3_leftRows.map Grid.ofRows
private theorem box17096_10_gram3_left_eq : splitChild? row17096Orientation.signs box17096_10_gram3_run0 0 0 2 3 (62023071060220) false = box17096_10_gram3_left := by decide +kernel

private def box17096_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram3_run0 0 0 2 3 (62023071060220) true).map Grid.toRows)
private def box17096_10_gram3_right : Option (Grid 12) := box17096_10_gram3_rightRows.map Grid.ofRows
private theorem box17096_10_gram3_right_eq : splitChild? row17096Orientation.signs box17096_10_gram3_run0 0 0 2 3 (62023071060220) true = box17096_10_gram3_right := by decide +kernel

private def box17096_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram3_left.bind (run row17096Orientation.signs 32 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795ba8487a284a2a6727562a67165a7a27684a571a5a6727562a67154b865a7a28784a571a58795756254b865a784a5a67154a871a587a284a27362863284327132))).map Grid.toRows)
private def box17096_10_gram4_run0 : Option (Grid 12) := box17096_10_gram4_run0Rows.map Grid.ofRows
private theorem box17096_10_gram4_run0_eq : (box17096_10_gram3_left.bind (run row17096Orientation.signs 32 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795ba8487a284a2a6727562a67165a7a27684a571a5a6727562a67154b865a7a28784a571a58795756254b865a784a5a67154a871a587a284a27362863284327132)) = box17096_10_gram4_run0 := by decide +kernel

private def box17096_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram4_run0.bind (run row17096Orientation.signs 26 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795))).map Grid.toRows)
private def box17096_10_gram4_run32 : Option (Grid 12) := box17096_10_gram4_run32Rows.map Grid.ofRows
private theorem box17096_10_gram4_run32_eq : (box17096_10_gram4_run0.bind (run row17096Orientation.signs 26 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795)) = box17096_10_gram4_run32 := by decide +kernel

private theorem box17096_10_gram4_run : box17096_10_gram3_left.bind (run row17096Orientation.signs 58 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795ba8487a284a2a6727562a67165a7a27684a571a5a6727562a67154b865a7a28784a571a58795756254b865a784a5a67154a871a587a284a27362863284327132) = box17096_10_gram4_run32 :=
  run_from_eq row17096Orientation.signs 32 26 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795ba8487a284a2a6727562a67165a7a27684a571a5a6727562a67154b865a7a28784a571a58795756254b865a784a5a67154a871a587a284a27362863284327132 box17096_10_gram4_run0_eq (box17096_10_gram4_run32_eq)

def box17096_10_gram4 : Tree 12 := .close 58 0x32a7a295a983a382a372a962a65273b9b7a8b786a2768795b975ba84a96487a284a2a6727562a671b7a886a765a7a27671a58795ba8487a284a2a6727562a67165a7a27684a571a5a6727562a67154b865a7a28784a571a58795756254b865a784a5a67154a871a587a284a27362863284327132
private theorem box17096_10_gram4_checked : box17096_10_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box17096_10_gram4_run (by decide +kernel)

private def box17096_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram3_right.bind (run row17096Orientation.signs 9 0xa276a295a983a672a6429832a281a3212130))).map Grid.toRows)
private def box17096_10_gram5_run0 : Option (Grid 12) := box17096_10_gram5_run0Rows.map Grid.ofRows
private theorem box17096_10_gram5_run0_eq : (box17096_10_gram3_right.bind (run row17096Orientation.signs 9 0xa276a295a983a672a6429832a281a3212130)) = box17096_10_gram5_run0 := by decide +kernel

private theorem box17096_10_gram5_run : box17096_10_gram3_right.bind (run row17096Orientation.signs 9 0xa276a295a983a672a6429832a281a3212130) = box17096_10_gram5_run0 :=
  box17096_10_gram5_run0_eq

def box17096_10_gram5 : Tree 12 := .close 9 0xa276a295a983a672a6429832a281a3212130
private theorem box17096_10_gram5_checked : box17096_10_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box17096_10_gram5_run (by decide +kernel)

def box17096_10_gram3 : Tree 12 := .split 24 0xa28787a2a67273b9b7a8a28787a2a28787a2ba81a287879587a27562b14232b9a287b796879586958295659297629452 2 3 (62023071060220) box17096_10_gram4 box17096_10_gram5
private theorem box17096_10_gram3_checked : box17096_10_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17096_10_gram3_run box17096_10_gram3_left_eq box17096_10_gram3_right_eq box17096_10_gram4_checked box17096_10_gram5_checked

def box17096_10_gram1 : Tree 12 := .split 1 0x9832 2 9 (-170255231025965) box17096_10_gram2 box17096_10_gram3
private theorem box17096_10_gram1_checked : box17096_10_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_10_gram1_run box17096_10_gram1_left_eq box17096_10_gram1_right_eq box17096_10_gram2_checked box17096_10_gram3_checked

private def box17096_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452))).map Grid.toRows)
private def box17096_10_gram6_run0 : Option (Grid 12) := box17096_10_gram6_run0Rows.map Grid.ofRows
private theorem box17096_10_gram6_run0_eq : (box17096_10_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452)) = box17096_10_gram6_run0 := by decide +kernel

private theorem box17096_10_gram6_run : box17096_10_gram0_right.bind (run row17096Orientation.signs 7 0xa287328075628042b29565929452) = box17096_10_gram6_run0 :=
  box17096_10_gram6_run0_eq

private def box17096_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram6_run0 0 0 2 3 (82989131844836) false).map Grid.toRows)
private def box17096_10_gram6_left : Option (Grid 12) := box17096_10_gram6_leftRows.map Grid.ofRows
private theorem box17096_10_gram6_left_eq : splitChild? row17096Orientation.signs box17096_10_gram6_run0 0 0 2 3 (82989131844836) false = box17096_10_gram6_left := by decide +kernel

private def box17096_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram6_run0 0 0 2 3 (82989131844836) true).map Grid.toRows)
private def box17096_10_gram6_right : Option (Grid 12) := box17096_10_gram6_rightRows.map Grid.ofRows
private theorem box17096_10_gram6_right_eq : splitChild? row17096Orientation.signs box17096_10_gram6_run0 0 0 2 3 (82989131844836) true = box17096_10_gram6_right := by decide +kernel

private theorem box17096_10_gram7_run : box17096_10_gram6_left.bind (run row17096Orientation.signs 0 0x0) = box17096_10_gram6_left :=
  run_from_zero row17096Orientation.signs 0 box17096_10_gram6_left

private def box17096_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram6_left 0 0 2 9 (-95669952123399) false).map Grid.toRows)
private def box17096_10_gram7_left : Option (Grid 12) := box17096_10_gram7_leftRows.map Grid.ofRows
private theorem box17096_10_gram7_left_eq : splitChild? row17096Orientation.signs box17096_10_gram6_left 0 0 2 9 (-95669952123399) false = box17096_10_gram7_left := by decide +kernel

private def box17096_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_10_gram6_left 0 0 2 9 (-95669952123399) true).map Grid.toRows)
private def box17096_10_gram7_right : Option (Grid 12) := box17096_10_gram7_rightRows.map Grid.ofRows
private theorem box17096_10_gram7_right_eq : splitChild? row17096Orientation.signs box17096_10_gram6_left 0 0 2 9 (-95669952123399) true = box17096_10_gram7_right := by decide +kernel

private def box17096_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram7_left.bind (run row17096Orientation.signs 3 0x42b554a77492))).map Grid.toRows)
private def box17096_10_gram8_run0 : Option (Grid 12) := box17096_10_gram8_run0Rows.map Grid.ofRows
private theorem box17096_10_gram8_run0_eq : (box17096_10_gram7_left.bind (run row17096Orientation.signs 3 0x42b554a77492)) = box17096_10_gram8_run0 := by decide +kernel

private theorem box17096_10_gram8_run : box17096_10_gram7_left.bind (run row17096Orientation.signs 3 0x42b554a77492) = box17096_10_gram8_run0 :=
  box17096_10_gram8_run0_eq

def box17096_10_gram8 : Tree 12 := .close 3 0x42b554a77492
private theorem box17096_10_gram8_checked : box17096_10_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box17096_10_gram8_run (by decide +kernel)

private def box17096_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462))).map Grid.toRows)
private def box17096_10_gram9_run0 : Option (Grid 12) := box17096_10_gram9_run0Rows.map Grid.ofRows
private theorem box17096_10_gram9_run0_eq : (box17096_10_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462)) = box17096_10_gram9_run0 := by decide +kernel

private theorem box17096_10_gram9_run : box17096_10_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462) = box17096_10_gram9_run0 :=
  box17096_10_gram9_run0_eq

def box17096_10_gram9 : Tree 12 := .close 7 0x427642b574a5b295749254929462
private theorem box17096_10_gram9_checked : box17096_10_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17096_10_gram9_run (by decide +kernel)

def box17096_10_gram7 : Tree 12 := .split 0 0x0 2 9 (-95669952123399) box17096_10_gram8 box17096_10_gram9
private theorem box17096_10_gram7_checked : box17096_10_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17096_10_gram7_run box17096_10_gram7_left_eq box17096_10_gram7_right_eq box17096_10_gram8_checked box17096_10_gram9_checked

private def box17096_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_10_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130))).map Grid.toRows)
private def box17096_10_gram10_run0 : Option (Grid 12) := box17096_10_gram10_run0Rows.map Grid.ofRows
private theorem box17096_10_gram10_run0_eq : (box17096_10_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130)) = box17096_10_gram10_run0 := by decide +kernel

private theorem box17096_10_gram10_run : box17096_10_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130) = box17096_10_gram10_run0 :=
  box17096_10_gram10_run0_eq

def box17096_10_gram10 : Tree 12 := .close 5 0x62a7a642a28182302130
private theorem box17096_10_gram10_checked : box17096_10_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box17096_10_gram10_run (by decide +kernel)

def box17096_10_gram6 : Tree 12 := .split 7 0xa287328075628042b29565929452 2 3 (82989131844836) box17096_10_gram7 box17096_10_gram10
private theorem box17096_10_gram6_checked : box17096_10_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_10_gram6_run box17096_10_gram6_left_eq box17096_10_gram6_right_eq box17096_10_gram7_checked box17096_10_gram10_checked

def box17096_10_gram0 : Tree 12 := .split 8 0x613063b951a892757382654251429460 2 9 (-131919912123289) box17096_10_gram1 box17096_10_gram6
private theorem box17096_10_gram0_checked : box17096_10_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_10_start = true :=
  Tree.checkToFrom_split_eq box17096_10_gram0_run box17096_10_gram0_left_eq box17096_10_gram0_right_eq box17096_10_gram1_checked box17096_10_gram6_checked

def box17096_10 : CoherenceTree 12 := .box box17096_10_gram0

theorem box17096_10_checked : box17096_10.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17096_10_gram0)
    box17096_10_start_eq box17096_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
