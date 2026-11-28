module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17096_8_start : Option (Grid 12) := box17096_8_startRows.map Grid.ofRows
private theorem box17096_8_start_eq : (some (angleStart row17096Pattern row17096Cuts (207482242207841, 207851678114774))) = box17096_8_start := by decide +kernel

private def box17096_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142))).map Grid.toRows)
private def box17096_8_gram0_run0 : Option (Grid 12) := box17096_8_gram0_run0Rows.map Grid.ofRows
private theorem box17096_8_gram0_run0_eq : (box17096_8_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142)) = box17096_8_gram0_run0 := by decide +kernel

private theorem box17096_8_gram0_run : box17096_8_start.bind (run row17096Orientation.signs 7 0xba81613063b951a87352b1425142) = box17096_8_gram0_run0 :=
  box17096_8_gram0_run0_eq

private def box17096_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram0_run0 0 0 2 9 (-130641247215583) false).map Grid.toRows)
private def box17096_8_gram0_left : Option (Grid 12) := box17096_8_gram0_leftRows.map Grid.ofRows
private theorem box17096_8_gram0_left_eq : splitChild? row17096Orientation.signs box17096_8_gram0_run0 0 0 2 9 (-130641247215583) false = box17096_8_gram0_left := by decide +kernel

private def box17096_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram0_run0 0 0 2 9 (-130641247215583) true).map Grid.toRows)
private def box17096_8_gram0_right : Option (Grid 12) := box17096_8_gram0_rightRows.map Grid.ofRows
private theorem box17096_8_gram0_right_eq : splitChild? row17096Orientation.signs box17096_8_gram0_run0 0 0 2 9 (-130641247215583) true = box17096_8_gram0_right := by decide +kernel

private def box17096_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram0_left.bind (run row17096Orientation.signs 1 0x9832))).map Grid.toRows)
private def box17096_8_gram1_run0 : Option (Grid 12) := box17096_8_gram1_run0Rows.map Grid.ofRows
private theorem box17096_8_gram1_run0_eq : (box17096_8_gram0_left.bind (run row17096Orientation.signs 1 0x9832)) = box17096_8_gram1_run0 := by decide +kernel

private theorem box17096_8_gram1_run : box17096_8_gram0_left.bind (run row17096Orientation.signs 1 0x9832) = box17096_8_gram1_run0 :=
  box17096_8_gram1_run0_eq

private def box17096_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram1_run0 0 0 2 9 (-169246462665179) false).map Grid.toRows)
private def box17096_8_gram1_left : Option (Grid 12) := box17096_8_gram1_leftRows.map Grid.ofRows
private theorem box17096_8_gram1_left_eq : splitChild? row17096Orientation.signs box17096_8_gram1_run0 0 0 2 9 (-169246462665179) false = box17096_8_gram1_left := by decide +kernel

private def box17096_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram1_run0 0 0 2 9 (-169246462665179) true).map Grid.toRows)
private def box17096_8_gram1_right : Option (Grid 12) := box17096_8_gram1_rightRows.map Grid.ofRows
private theorem box17096_8_gram1_right_eq : splitChild? row17096Orientation.signs box17096_8_gram1_run0 0 0 2 9 (-169246462665179) true = box17096_8_gram1_right := by decide +kernel

private def box17096_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram1_left.bind (run row17096Orientation.signs 6 0x92b6b295b985b29398323290))).map Grid.toRows)
private def box17096_8_gram2_run0 : Option (Grid 12) := box17096_8_gram2_run0Rows.map Grid.ofRows
private theorem box17096_8_gram2_run0_eq : (box17096_8_gram1_left.bind (run row17096Orientation.signs 6 0x92b6b295b985b29398323290)) = box17096_8_gram2_run0 := by decide +kernel

private theorem box17096_8_gram2_run : box17096_8_gram1_left.bind (run row17096Orientation.signs 6 0x92b6b295b985b29398323290) = box17096_8_gram2_run0 :=
  box17096_8_gram2_run0_eq

def box17096_8_gram2 : Tree 12 := .close 6 0x92b6b295b985b29398323290
private theorem box17096_8_gram2_checked : box17096_8_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_8_gram2_run (by decide +kernel)

private def box17096_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram1_right.bind (run row17096Orientation.signs 13 0x73b9b7a8a672a28787a2756232b9a287b7968795829565929762))).map Grid.toRows)
private def box17096_8_gram3_run0 : Option (Grid 12) := box17096_8_gram3_run0Rows.map Grid.ofRows
private theorem box17096_8_gram3_run0_eq : (box17096_8_gram1_right.bind (run row17096Orientation.signs 13 0x73b9b7a8a672a28787a2756232b9a287b7968795829565929762)) = box17096_8_gram3_run0 := by decide +kernel

private theorem box17096_8_gram3_run : box17096_8_gram1_right.bind (run row17096Orientation.signs 13 0x73b9b7a8a672a28787a2756232b9a287b7968795829565929762) = box17096_8_gram3_run0 :=
  box17096_8_gram3_run0_eq

private def box17096_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram3_run0 0 0 2 3 (62216596499581) false).map Grid.toRows)
private def box17096_8_gram3_left : Option (Grid 12) := box17096_8_gram3_leftRows.map Grid.ofRows
private theorem box17096_8_gram3_left_eq : splitChild? row17096Orientation.signs box17096_8_gram3_run0 0 0 2 3 (62216596499581) false = box17096_8_gram3_left := by decide +kernel

private def box17096_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram3_run0 0 0 2 3 (62216596499581) true).map Grid.toRows)
private def box17096_8_gram3_right : Option (Grid 12) := box17096_8_gram3_rightRows.map Grid.ofRows
private theorem box17096_8_gram3_right_eq : splitChild? row17096Orientation.signs box17096_8_gram3_run0 0 0 2 3 (62216596499581) true = box17096_8_gram3_right := by decide +kernel

private def box17096_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram3_left.bind (run row17096Orientation.signs 20 0xa675a6727562a65265a7a276a6727562a67165a7a27671a5a672756265a7a276a67171a571322130))).map Grid.toRows)
private def box17096_8_gram4_run0 : Option (Grid 12) := box17096_8_gram4_run0Rows.map Grid.ofRows
private theorem box17096_8_gram4_run0_eq : (box17096_8_gram3_left.bind (run row17096Orientation.signs 20 0xa675a6727562a65265a7a276a6727562a67165a7a27671a5a672756265a7a276a67171a571322130)) = box17096_8_gram4_run0 := by decide +kernel

private theorem box17096_8_gram4_run : box17096_8_gram3_left.bind (run row17096Orientation.signs 20 0xa675a6727562a65265a7a276a6727562a67165a7a27671a5a672756265a7a276a67171a571322130) = box17096_8_gram4_run0 :=
  box17096_8_gram4_run0_eq

def box17096_8_gram4 : Tree 12 := .close 20 0xa675a6727562a65265a7a276a6727562a67165a7a27671a5a672756265a7a276a67171a571322130
private theorem box17096_8_gram4_checked : box17096_8_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box17096_8_gram4_run (by decide +kernel)

private def box17096_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram3_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130))).map Grid.toRows)
private def box17096_8_gram5_run0 : Option (Grid 12) := box17096_8_gram5_run0Rows.map Grid.ofRows
private theorem box17096_8_gram5_run0_eq : (box17096_8_gram3_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130)) = box17096_8_gram5_run0 := by decide +kernel

private theorem box17096_8_gram5_run : box17096_8_gram3_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130) = box17096_8_gram5_run0 :=
  box17096_8_gram5_run0_eq

def box17096_8_gram5 : Tree 12 := .close 4 0xa264a672a2812130
private theorem box17096_8_gram5_checked : box17096_8_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box17096_8_gram5_run (by decide +kernel)

def box17096_8_gram3 : Tree 12 := .split 13 0x73b9b7a8a672a28787a2756232b9a287b7968795829565929762 2 3 (62216596499581) box17096_8_gram4 box17096_8_gram5
private theorem box17096_8_gram3_checked : box17096_8_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17096_8_gram3_run box17096_8_gram3_left_eq box17096_8_gram3_right_eq box17096_8_gram4_checked box17096_8_gram5_checked

def box17096_8_gram1 : Tree 12 := .split 1 0x9832 2 9 (-169246462665179) box17096_8_gram2 box17096_8_gram3
private theorem box17096_8_gram1_checked : box17096_8_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_8_gram1_run box17096_8_gram1_left_eq box17096_8_gram1_right_eq box17096_8_gram2_checked box17096_8_gram3_checked

private def box17096_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452))).map Grid.toRows)
private def box17096_8_gram6_run0 : Option (Grid 12) := box17096_8_gram6_run0Rows.map Grid.ofRows
private theorem box17096_8_gram6_run0_eq : (box17096_8_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452)) = box17096_8_gram6_run0 := by decide +kernel

private theorem box17096_8_gram6_run : box17096_8_gram0_right.bind (run row17096Orientation.signs 3 0x3280b2959452) = box17096_8_gram6_run0 :=
  box17096_8_gram6_run0_eq

private def box17096_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram6_run0 0 0 2 3 (82239529033677) false).map Grid.toRows)
private def box17096_8_gram6_left : Option (Grid 12) := box17096_8_gram6_leftRows.map Grid.ofRows
private theorem box17096_8_gram6_left_eq : splitChild? row17096Orientation.signs box17096_8_gram6_run0 0 0 2 3 (82239529033677) false = box17096_8_gram6_left := by decide +kernel

private def box17096_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram6_run0 0 0 2 3 (82239529033677) true).map Grid.toRows)
private def box17096_8_gram6_right : Option (Grid 12) := box17096_8_gram6_rightRows.map Grid.ofRows
private theorem box17096_8_gram6_right_eq : splitChild? row17096Orientation.signs box17096_8_gram6_run0 0 0 2 3 (82239529033677) true = box17096_8_gram6_right := by decide +kernel

private theorem box17096_8_gram7_run : box17096_8_gram6_left.bind (run row17096Orientation.signs 0 0x0) = box17096_8_gram6_left :=
  run_from_zero row17096Orientation.signs 0 box17096_8_gram6_left

private def box17096_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram6_left 0 0 2 9 (-92544171390625) false).map Grid.toRows)
private def box17096_8_gram7_left : Option (Grid 12) := box17096_8_gram7_leftRows.map Grid.ofRows
private theorem box17096_8_gram7_left_eq : splitChild? row17096Orientation.signs box17096_8_gram6_left 0 0 2 9 (-92544171390625) false = box17096_8_gram7_left := by decide +kernel

private def box17096_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_8_gram6_left 0 0 2 9 (-92544171390625) true).map Grid.toRows)
private def box17096_8_gram7_right : Option (Grid 12) := box17096_8_gram7_rightRows.map Grid.ofRows
private theorem box17096_8_gram7_right_eq : splitChild? row17096Orientation.signs box17096_8_gram6_left 0 0 2 9 (-92544171390625) true = box17096_8_gram7_right := by decide +kernel

private def box17096_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492))).map Grid.toRows)
private def box17096_8_gram8_run0 : Option (Grid 12) := box17096_8_gram8_run0Rows.map Grid.ofRows
private theorem box17096_8_gram8_run0_eq : (box17096_8_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492)) = box17096_8_gram8_run0 := by decide +kernel

private theorem box17096_8_gram8_run : box17096_8_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492) = box17096_8_gram8_run0 :=
  box17096_8_gram8_run0_eq

def box17096_8_gram8 : Tree 12 := .close 5 0x42b554a7756265927492
private theorem box17096_8_gram8_checked : box17096_8_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box17096_8_gram8_run (by decide +kernel)

private def box17096_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462))).map Grid.toRows)
private def box17096_8_gram9_run0 : Option (Grid 12) := box17096_8_gram9_run0Rows.map Grid.ofRows
private theorem box17096_8_gram9_run0_eq : (box17096_8_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462)) = box17096_8_gram9_run0 := by decide +kernel

private theorem box17096_8_gram9_run : box17096_8_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462) = box17096_8_gram9_run0 :=
  box17096_8_gram9_run0_eq

def box17096_8_gram9 : Tree 12 := .close 7 0x427642b574a5b295749254929462
private theorem box17096_8_gram9_checked : box17096_8_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box17096_8_gram9_run (by decide +kernel)

def box17096_8_gram7 : Tree 12 := .split 0 0x0 2 9 (-92544171390625) box17096_8_gram8 box17096_8_gram9
private theorem box17096_8_gram7_checked : box17096_8_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box17096_8_gram7_run box17096_8_gram7_left_eq box17096_8_gram7_right_eq box17096_8_gram8_checked box17096_8_gram9_checked

private def box17096_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_8_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130))).map Grid.toRows)
private def box17096_8_gram10_run0 : Option (Grid 12) := box17096_8_gram10_run0Rows.map Grid.ofRows
private theorem box17096_8_gram10_run0_eq : (box17096_8_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130)) = box17096_8_gram10_run0 := by decide +kernel

private theorem box17096_8_gram10_run : box17096_8_gram6_right.bind (run row17096Orientation.signs 5 0x62a7a642a28182302130) = box17096_8_gram10_run0 :=
  box17096_8_gram10_run0_eq

def box17096_8_gram10 : Tree 12 := .close 5 0x62a7a642a28182302130
private theorem box17096_8_gram10_checked : box17096_8_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17096_8_gram10_run (by decide +kernel)

def box17096_8_gram6 : Tree 12 := .split 3 0x3280b2959452 2 3 (82239529033677) box17096_8_gram7 box17096_8_gram10
private theorem box17096_8_gram6_checked : box17096_8_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_8_gram6_run box17096_8_gram6_left_eq box17096_8_gram6_right_eq box17096_8_gram7_checked box17096_8_gram10_checked

def box17096_8_gram0 : Tree 12 := .split 7 0xba81613063b951a87352b1425142 2 9 (-130641247215583) box17096_8_gram1 box17096_8_gram6
private theorem box17096_8_gram0_checked : box17096_8_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_8_start = true :=
  Tree.checkToFrom_split_eq box17096_8_gram0_run box17096_8_gram0_left_eq box17096_8_gram0_right_eq box17096_8_gram1_checked box17096_8_gram6_checked

def box17096_8 : CoherenceTree 12 := .box box17096_8_gram0

theorem box17096_8_checked : box17096_8.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17096_8_gram0)
    box17096_8_start_eq box17096_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
