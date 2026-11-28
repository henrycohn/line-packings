module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17096_3_start : Option (Grid 12) := box17096_3_startRows.map Grid.ofRows
private theorem box17096_3_start_eq : (some (angleStart row17096Pattern row17096Cuts (205635062673177, 206004498580110))) = box17096_3_start := by decide +kernel

private def box17096_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_start.bind (run row17096Orientation.signs 9 0x51b4b19391637382613063b951a8a2879275))).map Grid.toRows)
private def box17096_3_gram0_run0 : Option (Grid 12) := box17096_3_gram0_run0Rows.map Grid.ofRows
private theorem box17096_3_gram0_run0_eq : (box17096_3_start.bind (run row17096Orientation.signs 9 0x51b4b19391637382613063b951a8a2879275)) = box17096_3_gram0_run0 := by decide +kernel

private theorem box17096_3_gram0_run : box17096_3_start.bind (run row17096Orientation.signs 9 0x51b4b19391637382613063b951a8a2879275) = box17096_3_gram0_run0 :=
  box17096_3_gram0_run0_eq

private def box17096_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram0_run0 0 0 2 9 (-127459561297801) false).map Grid.toRows)
private def box17096_3_gram0_left : Option (Grid 12) := box17096_3_gram0_leftRows.map Grid.ofRows
private theorem box17096_3_gram0_left_eq : splitChild? row17096Orientation.signs box17096_3_gram0_run0 0 0 2 9 (-127459561297801) false = box17096_3_gram0_left := by decide +kernel

private def box17096_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram0_run0 0 0 2 9 (-127459561297801) true).map Grid.toRows)
private def box17096_3_gram0_right : Option (Grid 12) := box17096_3_gram0_rightRows.map Grid.ofRows
private theorem box17096_3_gram0_right_eq : splitChild? row17096Orientation.signs box17096_3_gram0_run0 0 0 2 9 (-127459561297801) true = box17096_3_gram0_right := by decide +kernel

private def box17096_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram0_left.bind (run row17096Orientation.signs 4 0xa287879598323290))).map Grid.toRows)
private def box17096_3_gram1_run0 : Option (Grid 12) := box17096_3_gram1_run0Rows.map Grid.ofRows
private theorem box17096_3_gram1_run0_eq : (box17096_3_gram0_left.bind (run row17096Orientation.signs 4 0xa287879598323290)) = box17096_3_gram1_run0 := by decide +kernel

private theorem box17096_3_gram1_run : box17096_3_gram0_left.bind (run row17096Orientation.signs 4 0xa287879598323290) = box17096_3_gram1_run0 :=
  box17096_3_gram1_run0_eq

private def box17096_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram1_run0 0 0 2 3 (62970992486640) false).map Grid.toRows)
private def box17096_3_gram1_left : Option (Grid 12) := box17096_3_gram1_leftRows.map Grid.ofRows
private theorem box17096_3_gram1_left_eq : splitChild? row17096Orientation.signs box17096_3_gram1_run0 0 0 2 3 (62970992486640) false = box17096_3_gram1_left := by decide +kernel

private def box17096_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram1_run0 0 0 2 3 (62970992486640) true).map Grid.toRows)
private def box17096_3_gram1_right : Option (Grid 12) := box17096_3_gram1_rightRows.map Grid.ofRows
private theorem box17096_3_gram1_right_eq : splitChild? row17096Orientation.signs box17096_3_gram1_run0 0 0 2 3 (62970992486640) true = box17096_3_gram1_right := by decide +kernel

private def box17096_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram1_left.bind (run row17096Orientation.signs 32 0x5463654365a254a253a243a2a382a672a542436163b9a5b854a861a7a3b6a276b6a4a6b3ba6384a2a382a672a37265a7a276a672a671a28771a587a27132a28787a273628432))).map Grid.toRows)
private def box17096_3_gram2_run0 : Option (Grid 12) := box17096_3_gram2_run0Rows.map Grid.ofRows
private theorem box17096_3_gram2_run0_eq : (box17096_3_gram1_left.bind (run row17096Orientation.signs 32 0x5463654365a254a253a243a2a382a672a542436163b9a5b854a861a7a3b6a276b6a4a6b3ba6384a2a382a672a37265a7a276a672a671a28771a587a27132a28787a273628432)) = box17096_3_gram2_run0 := by decide +kernel

private def box17096_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram2_run0.bind (run row17096Orientation.signs 3 0x5463654365a2))).map Grid.toRows)
private def box17096_3_gram2_run32 : Option (Grid 12) := box17096_3_gram2_run32Rows.map Grid.ofRows
private theorem box17096_3_gram2_run32_eq : (box17096_3_gram2_run0.bind (run row17096Orientation.signs 3 0x5463654365a2)) = box17096_3_gram2_run32 := by decide +kernel

private theorem box17096_3_gram2_run : box17096_3_gram1_left.bind (run row17096Orientation.signs 35 0x5463654365a254a253a243a2a382a672a542436163b9a5b854a861a7a3b6a276b6a4a6b3ba6384a2a382a672a37265a7a276a672a671a28771a587a27132a28787a273628432) = box17096_3_gram2_run32 :=
  run_from_eq row17096Orientation.signs 32 3 0x5463654365a254a253a243a2a382a672a542436163b9a5b854a861a7a3b6a276b6a4a6b3ba6384a2a382a672a37265a7a276a672a671a28771a587a27132a28787a273628432 box17096_3_gram2_run0_eq (box17096_3_gram2_run32_eq)

def box17096_3_gram2 : Tree 12 := .close 35 0x5463654365a254a253a243a2a382a672a542436163b9a5b854a861a7a3b6a276b6a4a6b3ba6384a2a382a672a37265a7a276a672a671a28771a587a27132a28787a273628432
private theorem box17096_3_gram2_checked : box17096_3_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17096_3_gram2_run (by decide +kernel)

private def box17096_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130))).map Grid.toRows)
private def box17096_3_gram3_run0 : Option (Grid 12) := box17096_3_gram3_run0Rows.map Grid.ofRows
private theorem box17096_3_gram3_run0_eq : (box17096_3_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130)) = box17096_3_gram3_run0 := by decide +kernel

private theorem box17096_3_gram3_run : box17096_3_gram1_right.bind (run row17096Orientation.signs 4 0xa264a672a2812130) = box17096_3_gram3_run0 :=
  box17096_3_gram3_run0_eq

def box17096_3_gram3 : Tree 12 := .close 4 0xa264a672a2812130
private theorem box17096_3_gram3_checked : box17096_3_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_3_gram3_run (by decide +kernel)

def box17096_3_gram1 : Tree 12 := .split 4 0xa287879598323290 2 3 (62970992486640) box17096_3_gram2 box17096_3_gram3
private theorem box17096_3_gram1_checked : box17096_3_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_3_gram1_run box17096_3_gram1_left_eq box17096_3_gram1_right_eq box17096_3_gram2_checked box17096_3_gram3_checked

private def box17096_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram0_right.bind (run row17096Orientation.signs 2 0x32809452))).map Grid.toRows)
private def box17096_3_gram4_run0 : Option (Grid 12) := box17096_3_gram4_run0Rows.map Grid.ofRows
private theorem box17096_3_gram4_run0_eq : (box17096_3_gram0_right.bind (run row17096Orientation.signs 2 0x32809452)) = box17096_3_gram4_run0 := by decide +kernel

private theorem box17096_3_gram4_run : box17096_3_gram0_right.bind (run row17096Orientation.signs 2 0x32809452) = box17096_3_gram4_run0 :=
  box17096_3_gram4_run0_eq

private def box17096_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram4_run0 0 0 2 3 (80076566388044) false).map Grid.toRows)
private def box17096_3_gram4_left : Option (Grid 12) := box17096_3_gram4_leftRows.map Grid.ofRows
private theorem box17096_3_gram4_left_eq : splitChild? row17096Orientation.signs box17096_3_gram4_run0 0 0 2 3 (80076566388044) false = box17096_3_gram4_left := by decide +kernel

private def box17096_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram4_run0 0 0 2 3 (80076566388044) true).map Grid.toRows)
private def box17096_3_gram4_right : Option (Grid 12) := box17096_3_gram4_rightRows.map Grid.ofRows
private theorem box17096_3_gram4_right_eq : splitChild? row17096Orientation.signs box17096_3_gram4_run0 0 0 2 3 (80076566388044) true = box17096_3_gram4_right := by decide +kernel

private theorem box17096_3_gram5_run : box17096_3_gram4_left.bind (run row17096Orientation.signs 0 0x0) = box17096_3_gram4_left :=
  run_from_zero row17096Orientation.signs 0 box17096_3_gram4_left

private def box17096_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram4_left 0 0 2 9 (-88187092656646) false).map Grid.toRows)
private def box17096_3_gram5_left : Option (Grid 12) := box17096_3_gram5_leftRows.map Grid.ofRows
private theorem box17096_3_gram5_left_eq : splitChild? row17096Orientation.signs box17096_3_gram4_left 0 0 2 9 (-88187092656646) false = box17096_3_gram5_left := by decide +kernel

private def box17096_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_3_gram4_left 0 0 2 9 (-88187092656646) true).map Grid.toRows)
private def box17096_3_gram5_right : Option (Grid 12) := box17096_3_gram5_rightRows.map Grid.ofRows
private theorem box17096_3_gram5_right_eq : splitChild? row17096Orientation.signs box17096_3_gram4_left 0 0 2 9 (-88187092656646) true = box17096_3_gram5_right := by decide +kernel

private def box17096_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram5_left.bind (run row17096Orientation.signs 10 0xa175716551b471647562654254a7756265927492))).map Grid.toRows)
private def box17096_3_gram6_run0 : Option (Grid 12) := box17096_3_gram6_run0Rows.map Grid.ofRows
private theorem box17096_3_gram6_run0_eq : (box17096_3_gram5_left.bind (run row17096Orientation.signs 10 0xa175716551b471647562654254a7756265927492)) = box17096_3_gram6_run0 := by decide +kernel

private theorem box17096_3_gram6_run : box17096_3_gram5_left.bind (run row17096Orientation.signs 10 0xa175716551b471647562654254a7756265927492) = box17096_3_gram6_run0 :=
  box17096_3_gram6_run0_eq

def box17096_3_gram6 : Tree 12 := .close 10 0xa175716551b471647562654254a7756265927492
private theorem box17096_3_gram6_checked : box17096_3_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box17096_3_gram6_run (by decide +kernel)

private def box17096_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462))).map Grid.toRows)
private def box17096_3_gram7_run0 : Option (Grid 12) := box17096_3_gram7_run0Rows.map Grid.ofRows
private theorem box17096_3_gram7_run0_eq : (box17096_3_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462)) = box17096_3_gram7_run0 := by decide +kernel

private theorem box17096_3_gram7_run : box17096_3_gram5_right.bind (run row17096Orientation.signs 4 0x74a5749254929462) = box17096_3_gram7_run0 :=
  box17096_3_gram7_run0_eq

def box17096_3_gram7 : Tree 12 := .close 4 0x74a5749254929462
private theorem box17096_3_gram7_checked : box17096_3_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box17096_3_gram7_run (by decide +kernel)

def box17096_3_gram5 : Tree 12 := .split 0 0x0 2 9 (-88187092656646) box17096_3_gram6 box17096_3_gram7
private theorem box17096_3_gram5_checked : box17096_3_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box17096_3_gram5_run box17096_3_gram5_left_eq box17096_3_gram5_right_eq box17096_3_gram6_checked box17096_3_gram7_checked

private def box17096_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_3_gram4_right.bind (run row17096Orientation.signs 5 0xa264a672a28182302130))).map Grid.toRows)
private def box17096_3_gram8_run0 : Option (Grid 12) := box17096_3_gram8_run0Rows.map Grid.ofRows
private theorem box17096_3_gram8_run0_eq : (box17096_3_gram4_right.bind (run row17096Orientation.signs 5 0xa264a672a28182302130)) = box17096_3_gram8_run0 := by decide +kernel

private theorem box17096_3_gram8_run : box17096_3_gram4_right.bind (run row17096Orientation.signs 5 0xa264a672a28182302130) = box17096_3_gram8_run0 :=
  box17096_3_gram8_run0_eq

def box17096_3_gram8 : Tree 12 := .close 5 0xa264a672a28182302130
private theorem box17096_3_gram8_checked : box17096_3_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box17096_3_gram8_run (by decide +kernel)

def box17096_3_gram4 : Tree 12 := .split 2 0x32809452 2 3 (80076566388044) box17096_3_gram5 box17096_3_gram8
private theorem box17096_3_gram4_checked : box17096_3_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_3_gram4_run box17096_3_gram4_left_eq box17096_3_gram4_right_eq box17096_3_gram5_checked box17096_3_gram8_checked

def box17096_3_gram0 : Tree 12 := .split 9 0x51b4b19391637382613063b951a8a2879275 2 9 (-127459561297801) box17096_3_gram1 box17096_3_gram4
private theorem box17096_3_gram0_checked : box17096_3_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_3_start = true :=
  Tree.checkToFrom_split_eq box17096_3_gram0_run box17096_3_gram0_left_eq box17096_3_gram0_right_eq box17096_3_gram1_checked box17096_3_gram4_checked

def box17096_3 : CoherenceTree 12 := .box box17096_3_gram0

theorem box17096_3_checked : box17096_3.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17096_3_gram0)
    box17096_3_start_eq box17096_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
