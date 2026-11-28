module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17096_2_start : Option (Grid 12) := box17096_2_startRows.map Grid.ofRows
private theorem box17096_2_start_eq : (some (angleStart row17096Pattern row17096Cuts (205265626766245, 205635062673177))) = box17096_2_start := by decide +kernel

private def box17096_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_start.bind (run row17096Orientation.signs 7 0xb1939163613063b951a8a2879275))).map Grid.toRows)
private def box17096_2_gram0_run0 : Option (Grid 12) := box17096_2_gram0_run0Rows.map Grid.ofRows
private theorem box17096_2_gram0_run0_eq : (box17096_2_start.bind (run row17096Orientation.signs 7 0xb1939163613063b951a8a2879275)) = box17096_2_gram0_run0 := by decide +kernel

private theorem box17096_2_gram0_run : box17096_2_start.bind (run row17096Orientation.signs 7 0xb1939163613063b951a8a2879275) = box17096_2_gram0_run0 :=
  box17096_2_gram0_run0_eq

private def box17096_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram0_run0 0 0 2 9 (-126825762067799) false).map Grid.toRows)
private def box17096_2_gram0_left : Option (Grid 12) := box17096_2_gram0_leftRows.map Grid.ofRows
private theorem box17096_2_gram0_left_eq : splitChild? row17096Orientation.signs box17096_2_gram0_run0 0 0 2 9 (-126825762067799) false = box17096_2_gram0_left := by decide +kernel

private def box17096_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram0_run0 0 0 2 9 (-126825762067799) true).map Grid.toRows)
private def box17096_2_gram0_right : Option (Grid 12) := box17096_2_gram0_rightRows.map Grid.ofRows
private theorem box17096_2_gram0_right_eq : splitChild? row17096Orientation.signs box17096_2_gram0_run0 0 0 2 9 (-126825762067799) true = box17096_2_gram0_right := by decide +kernel

private def box17096_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a2a287879598323290))).map Grid.toRows)
private def box17096_2_gram1_run0 : Option (Grid 12) := box17096_2_gram1_run0Rows.map Grid.ofRows
private theorem box17096_2_gram1_run0_eq : (box17096_2_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a2a287879598323290)) = box17096_2_gram1_run0 := by decide +kernel

private theorem box17096_2_gram1_run : box17096_2_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a2a287879598323290) = box17096_2_gram1_run0 :=
  box17096_2_gram1_run0_eq

private def box17096_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram1_run0 0 0 2 3 (63028083546665) false).map Grid.toRows)
private def box17096_2_gram1_left : Option (Grid 12) := box17096_2_gram1_leftRows.map Grid.ofRows
private theorem box17096_2_gram1_left_eq : splitChild? row17096Orientation.signs box17096_2_gram1_run0 0 0 2 3 (63028083546665) false = box17096_2_gram1_left := by decide +kernel

private def box17096_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram1_run0 0 0 2 3 (63028083546665) true).map Grid.toRows)
private def box17096_2_gram1_right : Option (Grid 12) := box17096_2_gram1_rightRows.map Grid.ofRows
private theorem box17096_2_gram1_right_eq : splitChild? row17096Orientation.signs box17096_2_gram1_run0 0 0 2 3 (63028083546665) true = box17096_2_gram1_right := by decide +kernel

private def box17096_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram1_left.bind (run row17096Orientation.signs 16 0x21a551b4a263a382a672a642a28154a782a7a3b674a6a276a672a642a2812130))).map Grid.toRows)
private def box17096_2_gram2_run0 : Option (Grid 12) := box17096_2_gram2_run0Rows.map Grid.ofRows
private theorem box17096_2_gram2_run0_eq : (box17096_2_gram1_left.bind (run row17096Orientation.signs 16 0x21a551b4a263a382a672a642a28154a782a7a3b674a6a276a672a642a2812130)) = box17096_2_gram2_run0 := by decide +kernel

private theorem box17096_2_gram2_run : box17096_2_gram1_left.bind (run row17096Orientation.signs 16 0x21a551b4a263a382a672a642a28154a782a7a3b674a6a276a672a642a2812130) = box17096_2_gram2_run0 :=
  box17096_2_gram2_run0_eq

def box17096_2_gram2 : Tree 12 := .close 16 0x21a551b4a263a382a672a642a28154a782a7a3b674a6a276a672a642a2812130
private theorem box17096_2_gram2_checked : box17096_2_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_2_gram2_run (by decide +kernel)

private def box17096_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130))).map Grid.toRows)
private def box17096_2_gram3_run0 : Option (Grid 12) := box17096_2_gram3_run0Rows.map Grid.ofRows
private theorem box17096_2_gram3_run0_eq : (box17096_2_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130)) = box17096_2_gram3_run0 := by decide +kernel

private theorem box17096_2_gram3_run : box17096_2_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130) = box17096_2_gram3_run0 :=
  box17096_2_gram3_run0_eq

def box17096_2_gram3 : Tree 12 := .close 4 0xa264a672a2812130
private theorem box17096_2_gram3_checked : box17096_2_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_2_gram3_run (by decide +kernel)

def box17096_2_gram1 : Tree 12 := .split 8 0xa28787a2a28787a2a287879598323290 2 3 (63028083546665) box17096_2_gram2 box17096_2_gram3
private theorem box17096_2_gram1_checked : box17096_2_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_2_gram1_run box17096_2_gram1_left_eq box17096_2_gram1_right_eq box17096_2_gram2_checked box17096_2_gram3_checked

private def box17096_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram0_right.bind (run row17096Orientation.signs 2 0x32809452))).map Grid.toRows)
private def box17096_2_gram4_run0 : Option (Grid 12) := box17096_2_gram4_run0Rows.map Grid.ofRows
private theorem box17096_2_gram4_run0_eq : (box17096_2_gram0_right.bind (run row17096Orientation.signs 2 0x32809452)) = box17096_2_gram4_run0 := by decide +kernel

private theorem box17096_2_gram4_run : box17096_2_gram0_right.bind (run row17096Orientation.signs 2 0x32809452) = box17096_2_gram4_run0 :=
  box17096_2_gram4_run0_eq

private def box17096_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram4_run0 0 0 2 3 (79603735230258) false).map Grid.toRows)
private def box17096_2_gram4_left : Option (Grid 12) := box17096_2_gram4_leftRows.map Grid.ofRows
private theorem box17096_2_gram4_left_eq : splitChild? row17096Orientation.signs box17096_2_gram4_run0 0 0 2 3 (79603735230258) false = box17096_2_gram4_left := by decide +kernel

private def box17096_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram4_run0 0 0 2 3 (79603735230258) true).map Grid.toRows)
private def box17096_2_gram4_right : Option (Grid 12) := box17096_2_gram4_rightRows.map Grid.ofRows
private theorem box17096_2_gram4_right_eq : splitChild? row17096Orientation.signs box17096_2_gram4_run0 0 0 2 3 (79603735230258) true = box17096_2_gram4_right := by decide +kernel

private theorem box17096_2_gram5_run : box17096_2_gram4_left.bind (run row17096Orientation.signs 0 0x0) = box17096_2_gram4_left :=
  run_from_zero row17096Orientation.signs 0 box17096_2_gram4_left

private def box17096_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram4_left 0 0 2 9 (-87421111765110) false).map Grid.toRows)
private def box17096_2_gram5_left : Option (Grid 12) := box17096_2_gram5_leftRows.map Grid.ofRows
private theorem box17096_2_gram5_left_eq : splitChild? row17096Orientation.signs box17096_2_gram4_left 0 0 2 9 (-87421111765110) false = box17096_2_gram5_left := by decide +kernel

private def box17096_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_2_gram4_left 0 0 2 9 (-87421111765110) true).map Grid.toRows)
private def box17096_2_gram5_right : Option (Grid 12) := box17096_2_gram5_rightRows.map Grid.ofRows
private theorem box17096_2_gram5_right_eq : splitChild? row17096Orientation.signs box17096_2_gram4_left 0 0 2 9 (-87421111765110) true = box17096_2_gram5_right := by decide +kernel

private def box17096_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram5_left.bind (run row17096Orientation.signs 11 0xa17551b47164749275629452654254a7756265927492))).map Grid.toRows)
private def box17096_2_gram6_run0 : Option (Grid 12) := box17096_2_gram6_run0Rows.map Grid.ofRows
private theorem box17096_2_gram6_run0_eq : (box17096_2_gram5_left.bind (run row17096Orientation.signs 11 0xa17551b47164749275629452654254a7756265927492)) = box17096_2_gram6_run0 := by decide +kernel

private theorem box17096_2_gram6_run : box17096_2_gram5_left.bind (run row17096Orientation.signs 11 0xa17551b47164749275629452654254a7756265927492) = box17096_2_gram6_run0 :=
  box17096_2_gram6_run0_eq

def box17096_2_gram6 : Tree 12 := .close 11 0xa17551b47164749275629452654254a7756265927492
private theorem box17096_2_gram6_checked : box17096_2_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box17096_2_gram6_run (by decide +kernel)

private def box17096_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462))).map Grid.toRows)
private def box17096_2_gram7_run0 : Option (Grid 12) := box17096_2_gram7_run0Rows.map Grid.ofRows
private theorem box17096_2_gram7_run0_eq : (box17096_2_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462)) = box17096_2_gram7_run0 := by decide +kernel

private theorem box17096_2_gram7_run : box17096_2_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462) = box17096_2_gram7_run0 :=
  box17096_2_gram7_run0_eq

def box17096_2_gram7 : Tree 12 := .close 4 0x74a5749254929462
private theorem box17096_2_gram7_checked : box17096_2_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box17096_2_gram7_run (by decide +kernel)

def box17096_2_gram5 : Tree 12 := .split 0 0x0 2 9 (-87421111765110) box17096_2_gram6 box17096_2_gram7
private theorem box17096_2_gram5_checked : box17096_2_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box17096_2_gram5_run box17096_2_gram5_left_eq box17096_2_gram5_right_eq box17096_2_gram6_checked box17096_2_gram7_checked

private def box17096_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_2_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130))).map Grid.toRows)
private def box17096_2_gram8_run0 : Option (Grid 12) := box17096_2_gram8_run0Rows.map Grid.ofRows
private theorem box17096_2_gram8_run0_eq : (box17096_2_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130)) = box17096_2_gram8_run0 := by decide +kernel

private theorem box17096_2_gram8_run : box17096_2_gram4_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130) = box17096_2_gram8_run0 :=
  box17096_2_gram8_run0_eq

def box17096_2_gram8 : Tree 12 := .close 4 0xa264a672a2812130
private theorem box17096_2_gram8_checked : box17096_2_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_2_gram8_run (by decide +kernel)

def box17096_2_gram4 : Tree 12 := .split 2 0x32809452 2 3 (79603735230258) box17096_2_gram5 box17096_2_gram8
private theorem box17096_2_gram4_checked : box17096_2_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_2_gram4_run box17096_2_gram4_left_eq box17096_2_gram4_right_eq box17096_2_gram5_checked box17096_2_gram8_checked

def box17096_2_gram0 : Tree 12 := .split 7 0xb1939163613063b951a8a2879275 2 9 (-126825762067799) box17096_2_gram1 box17096_2_gram4
private theorem box17096_2_gram0_checked : box17096_2_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_2_start = true :=
  Tree.checkToFrom_split_eq box17096_2_gram0_run box17096_2_gram0_left_eq box17096_2_gram0_right_eq box17096_2_gram1_checked box17096_2_gram4_checked

def box17096_2 : CoherenceTree 12 := .box box17096_2_gram0

theorem box17096_2_checked : box17096_2.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17096_2_gram0)
    box17096_2_start_eq box17096_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
