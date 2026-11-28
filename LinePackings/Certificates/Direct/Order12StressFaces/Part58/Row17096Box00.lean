module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box17096_0_start : Option (Grid 12) := box17096_0_startRows.map Grid.ofRows
private theorem box17096_0_start_eq : (some (angleStart row17096Pattern row17096Cuts (203787883138514, 204526754952379))) = box17096_0_start := by decide +kernel

private def box17096_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_0_start.bind (run row17096Orientation.signs 6 0xb19391633280613063b9a287))).map Grid.toRows)
private def box17096_0_gram0_run0 : Option (Grid 12) := box17096_0_gram0_run0Rows.map Grid.ofRows
private theorem box17096_0_gram0_run0_eq : (box17096_0_start.bind (run row17096Orientation.signs 6 0xb19391633280613063b9a287)) = box17096_0_gram0_run0 := by decide +kernel

private theorem box17096_0_gram0_run : box17096_0_start.bind (run row17096Orientation.signs 6 0xb19391633280613063b9a287) = box17096_0_gram0_run0 :=
  box17096_0_gram0_run0_eq

private def box17096_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_0_gram0_run0 0 0 2 9 (-123680246228921) false).map Grid.toRows)
private def box17096_0_gram0_left : Option (Grid 12) := box17096_0_gram0_leftRows.map Grid.ofRows
private theorem box17096_0_gram0_left_eq : splitChild? row17096Orientation.signs box17096_0_gram0_run0 0 0 2 9 (-123680246228921) false = box17096_0_gram0_left := by decide +kernel

private def box17096_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_0_gram0_run0 0 0 2 9 (-123680246228921) true).map Grid.toRows)
private def box17096_0_gram0_right : Option (Grid 12) := box17096_0_gram0_rightRows.map Grid.ofRows
private theorem box17096_0_gram0_right_eq : splitChild? row17096Orientation.signs box17096_0_gram0_run0 0 0 2 9 (-123680246228921) true = box17096_0_gram0_right := by decide +kernel

private def box17096_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_0_gram0_left.bind (run row17096Orientation.signs 10 0x109551b454a774a6a672a281a287219687959832))).map Grid.toRows)
private def box17096_0_gram1_run0 : Option (Grid 12) := box17096_0_gram1_run0Rows.map Grid.ofRows
private theorem box17096_0_gram1_run0_eq : (box17096_0_gram0_left.bind (run row17096Orientation.signs 10 0x109551b454a774a6a672a281a287219687959832)) = box17096_0_gram1_run0 := by decide +kernel

private theorem box17096_0_gram1_run : box17096_0_gram0_left.bind (run row17096Orientation.signs 10 0x109551b454a774a6a672a281a287219687959832) = box17096_0_gram1_run0 :=
  box17096_0_gram1_run0_eq

def box17096_0_gram1 : Tree 12 := .close 10 0x109551b454a774a6a672a281a287219687959832
private theorem box17096_0_gram1_checked : box17096_0_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box17096_0_gram1_run (by decide +kernel)

private def box17096_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_0_gram0_right.bind (run row17096Orientation.signs 1 0x6592))).map Grid.toRows)
private def box17096_0_gram2_run0 : Option (Grid 12) := box17096_0_gram2_run0Rows.map Grid.ofRows
private theorem box17096_0_gram2_run0_eq : (box17096_0_gram0_right.bind (run row17096Orientation.signs 1 0x6592)) = box17096_0_gram2_run0 := by decide +kernel

private theorem box17096_0_gram2_run : box17096_0_gram0_right.bind (run row17096Orientation.signs 1 0x6592) = box17096_0_gram2_run0 :=
  box17096_0_gram2_run0_eq

private def box17096_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_0_gram2_run0 0 0 2 3 (76011852269560) false).map Grid.toRows)
private def box17096_0_gram2_left : Option (Grid 12) := box17096_0_gram2_leftRows.map Grid.ofRows
private theorem box17096_0_gram2_left_eq : splitChild? row17096Orientation.signs box17096_0_gram2_run0 0 0 2 3 (76011852269560) false = box17096_0_gram2_left := by decide +kernel

private def box17096_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_0_gram2_run0 0 0 2 3 (76011852269560) true).map Grid.toRows)
private def box17096_0_gram2_right : Option (Grid 12) := box17096_0_gram2_rightRows.map Grid.ofRows
private theorem box17096_0_gram2_right_eq : splitChild? row17096Orientation.signs box17096_0_gram2_run0 0 0 2 3 (76011852269560) true = box17096_0_gram2_right := by decide +kernel

private def box17096_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_0_gram2_left.bind (run row17096Orientation.signs 9 0xa652654254a774a6a276a672a642a2812130))).map Grid.toRows)
private def box17096_0_gram3_run0 : Option (Grid 12) := box17096_0_gram3_run0Rows.map Grid.ofRows
private theorem box17096_0_gram3_run0_eq : (box17096_0_gram2_left.bind (run row17096Orientation.signs 9 0xa652654254a774a6a276a672a642a2812130)) = box17096_0_gram3_run0 := by decide +kernel

private theorem box17096_0_gram3_run : box17096_0_gram2_left.bind (run row17096Orientation.signs 9 0xa652654254a774a6a276a672a642a2812130) = box17096_0_gram3_run0 :=
  box17096_0_gram3_run0_eq

def box17096_0_gram3 : Tree 12 := .close 9 0xa652654254a774a6a276a672a642a2812130
private theorem box17096_0_gram3_checked : box17096_0_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box17096_0_gram3_run (by decide +kernel)

private def box17096_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_0_gram2_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130))).map Grid.toRows)
private def box17096_0_gram4_run0 : Option (Grid 12) := box17096_0_gram4_run0Rows.map Grid.ofRows
private theorem box17096_0_gram4_run0_eq : (box17096_0_gram2_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130)) = box17096_0_gram4_run0 := by decide +kernel

private theorem box17096_0_gram4_run : box17096_0_gram2_right.bind (run row17096Orientation.signs 4 0xa672a642a2812130) = box17096_0_gram4_run0 :=
  box17096_0_gram4_run0_eq

def box17096_0_gram4 : Tree 12 := .close 4 0xa672a642a2812130
private theorem box17096_0_gram4_checked : box17096_0_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box17096_0_gram4_run (by decide +kernel)

def box17096_0_gram2 : Tree 12 := .split 1 0x6592 2 3 (76011852269560) box17096_0_gram3 box17096_0_gram4
private theorem box17096_0_gram2_checked : box17096_0_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_0_gram2_run box17096_0_gram2_left_eq box17096_0_gram2_right_eq box17096_0_gram3_checked box17096_0_gram4_checked

def box17096_0_gram0 : Tree 12 := .split 6 0xb19391633280613063b9a287 2 9 (-123680246228921) box17096_0_gram1 box17096_0_gram2
private theorem box17096_0_gram0_checked : box17096_0_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_0_start = true :=
  Tree.checkToFrom_split_eq box17096_0_gram0_run box17096_0_gram0_left_eq box17096_0_gram0_right_eq box17096_0_gram1_checked box17096_0_gram2_checked

def box17096_0 : CoherenceTree 12 := .box box17096_0_gram0

theorem box17096_0_checked : box17096_0.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box17096_0_gram0)
    box17096_0_start_eq box17096_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
