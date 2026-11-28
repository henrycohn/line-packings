module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box17094_8_start : Option (Grid 12) := box17094_8_startRows.map Grid.ofRows
private theorem box17094_8_start_eq : (some (angleStart row17094Pattern row17094Cuts (208221114021707, 208590549928640))) = box17094_8_start := by decide +kernel

private def box17094_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_start.bind (run row17094Orientation.signs 1 0xa6b7))).map Grid.toRows)
private def box17094_8_gram0_run0 : Option (Grid 12) := box17094_8_gram0_run0Rows.map Grid.ofRows
private theorem box17094_8_gram0_run0_eq : (box17094_8_start.bind (run row17094Orientation.signs 1 0xa6b7)) = box17094_8_gram0_run0 := by decide +kernel

private theorem box17094_8_gram0_run : box17094_8_start.bind (run row17094Orientation.signs 1 0xa6b7) = box17094_8_gram0_run0 :=
  box17094_8_gram0_run0_eq

private def box17094_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram0_run0 0 0 4 7 (-131919912123289) false).map Grid.toRows)
private def box17094_8_gram0_left : Option (Grid 12) := box17094_8_gram0_leftRows.map Grid.ofRows
private theorem box17094_8_gram0_left_eq : splitChild? row17094Orientation.signs box17094_8_gram0_run0 0 0 4 7 (-131919912123289) false = box17094_8_gram0_left := by decide +kernel

private def box17094_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram0_run0 0 0 4 7 (-131919912123289) true).map Grid.toRows)
private def box17094_8_gram0_right : Option (Grid 12) := box17094_8_gram0_rightRows.map Grid.ofRows
private theorem box17094_8_gram0_right_eq : splitChild? row17094Orientation.signs box17094_8_gram0_run0 0 0 4 7 (-131919912123289) true = box17094_8_gram0_right := by decide +kernel

private theorem box17094_8_gram1_run : box17094_8_gram0_left.bind (run row17094Orientation.signs 0 0x0) = box17094_8_gram0_left :=
  run_from_zero row17094Orientation.signs 0 box17094_8_gram0_left

private def box17094_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram0_left 0 0 4 7 (-170255231025965) false).map Grid.toRows)
private def box17094_8_gram1_left : Option (Grid 12) := box17094_8_gram1_leftRows.map Grid.ofRows
private theorem box17094_8_gram1_left_eq : splitChild? row17094Orientation.signs box17094_8_gram0_left 0 0 4 7 (-170255231025965) false = box17094_8_gram1_left := by decide +kernel

private def box17094_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram0_left 0 0 4 7 (-170255231025965) true).map Grid.toRows)
private def box17094_8_gram1_right : Option (Grid 12) := box17094_8_gram1_rightRows.map Grid.ofRows
private theorem box17094_8_gram1_right_eq : splitChild? row17094Orientation.signs box17094_8_gram0_left 0 0 4 7 (-170255231025965) true = box17094_8_gram1_right := by decide +kernel

private def box17094_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_gram1_left.bind (run row17094Orientation.signs 7 0x87a17164b8a287a2a27661a4a674))).map Grid.toRows)
private def box17094_8_gram2_run0 : Option (Grid 12) := box17094_8_gram2_run0Rows.map Grid.ofRows
private theorem box17094_8_gram2_run0_eq : (box17094_8_gram1_left.bind (run row17094Orientation.signs 7 0x87a17164b8a287a2a27661a4a674)) = box17094_8_gram2_run0 := by decide +kernel

private theorem box17094_8_gram2_run : box17094_8_gram1_left.bind (run row17094Orientation.signs 7 0x87a17164b8a287a2a27661a4a674) = box17094_8_gram2_run0 :=
  box17094_8_gram2_run0_eq

private def box17094_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram2_run0 0 0 4 7 (-189422890477303) false).map Grid.toRows)
private def box17094_8_gram2_left : Option (Grid 12) := box17094_8_gram2_leftRows.map Grid.ofRows
private theorem box17094_8_gram2_left_eq : splitChild? row17094Orientation.signs box17094_8_gram2_run0 0 0 4 7 (-189422890477303) false = box17094_8_gram2_left := by decide +kernel

private def box17094_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_8_gram2_run0 0 0 4 7 (-189422890477303) true).map Grid.toRows)
private def box17094_8_gram2_right : Option (Grid 12) := box17094_8_gram2_rightRows.map Grid.ofRows
private theorem box17094_8_gram2_right_eq : splitChild? row17094Orientation.signs box17094_8_gram2_run0 0 0 4 7 (-189422890477303) true = box17094_8_gram2_right := by decide +kernel

private def box17094_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_gram2_left.bind (run row17094Orientation.signs 29 0x958797b68795b98597859875756287a198b765b7b8a7b89797b68795b6a471647562654287a198b7a6b765b797b64276b7a4b6a471a461a4a674))).map Grid.toRows)
private def box17094_8_gram3_run0 : Option (Grid 12) := box17094_8_gram3_run0Rows.map Grid.ofRows
private theorem box17094_8_gram3_run0_eq : (box17094_8_gram2_left.bind (run row17094Orientation.signs 29 0x958797b68795b98597859875756287a198b765b7b8a7b89797b68795b6a471647562654287a198b7a6b765b797b64276b7a4b6a471a461a4a674)) = box17094_8_gram3_run0 := by decide +kernel

private theorem box17094_8_gram3_run : box17094_8_gram2_left.bind (run row17094Orientation.signs 29 0x958797b68795b98597859875756287a198b765b7b8a7b89797b68795b6a471647562654287a198b7a6b765b797b64276b7a4b6a471a461a4a674) = box17094_8_gram3_run0 :=
  box17094_8_gram3_run0_eq

def box17094_8_gram3 : Tree 12 := .close 29 0x958797b68795b98597859875756287a198b765b7b8a7b89797b68795b6a471647562654287a198b7a6b765b797b64276b7a4b6a471a461a4a674
private theorem box17094_8_gram3_checked : box17094_8_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_8_gram3_run (by decide +kernel)

private def box17094_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_gram2_right.bind (run row17094Orientation.signs 7 0x42b5b2a4a27442b5b2a4a2744276))).map Grid.toRows)
private def box17094_8_gram4_run0 : Option (Grid 12) := box17094_8_gram4_run0Rows.map Grid.ofRows
private theorem box17094_8_gram4_run0_eq : (box17094_8_gram2_right.bind (run row17094Orientation.signs 7 0x42b5b2a4a27442b5b2a4a2744276)) = box17094_8_gram4_run0 := by decide +kernel

private theorem box17094_8_gram4_run : box17094_8_gram2_right.bind (run row17094Orientation.signs 7 0x42b5b2a4a27442b5b2a4a2744276) = box17094_8_gram4_run0 :=
  box17094_8_gram4_run0_eq

def box17094_8_gram4 : Tree 12 := .close 7 0x42b5b2a4a27442b5b2a4a2744276
private theorem box17094_8_gram4_checked : box17094_8_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_8_gram4_run (by decide +kernel)

def box17094_8_gram2 : Tree 12 := .split 7 0x87a17164b8a287a2a27661a4a674 4 7 (-189422890477303) box17094_8_gram3 box17094_8_gram4
private theorem box17094_8_gram2_checked : box17094_8_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_8_gram2_run box17094_8_gram2_left_eq box17094_8_gram2_right_eq box17094_8_gram3_checked box17094_8_gram4_checked

private def box17094_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_gram1_right.bind (run row17094Orientation.signs 30 0x764274a642b5b2a4a264a672a642a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a2764276b7a4a674))).map Grid.toRows)
private def box17094_8_gram5_run0 : Option (Grid 12) := box17094_8_gram5_run0Rows.map Grid.ofRows
private theorem box17094_8_gram5_run0_eq : (box17094_8_gram1_right.bind (run row17094Orientation.signs 30 0x764274a642b5b2a4a264a672a642a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a2764276b7a4a674)) = box17094_8_gram5_run0 := by decide +kernel

private theorem box17094_8_gram5_run : box17094_8_gram1_right.bind (run row17094Orientation.signs 30 0x764274a642b5b2a4a264a672a642a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a2764276b7a4a674) = box17094_8_gram5_run0 :=
  box17094_8_gram5_run0_eq

def box17094_8_gram5 : Tree 12 := .close 30 0x764274a642b5b2a4a264a672a642a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a2764276b7a4a674
private theorem box17094_8_gram5_checked : box17094_8_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_8_gram5_run (by decide +kernel)

def box17094_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-170255231025965) box17094_8_gram2 box17094_8_gram5
private theorem box17094_8_gram1_checked : box17094_8_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_8_gram1_run box17094_8_gram1_left_eq box17094_8_gram1_right_eq box17094_8_gram2_checked box17094_8_gram5_checked

private def box17094_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_8_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_8_gram6_run0 : Option (Grid 12) := box17094_8_gram6_run0Rows.map Grid.ofRows
private theorem box17094_8_gram6_run0_eq : (box17094_8_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_8_gram6_run0 := by decide +kernel

private theorem box17094_8_gram6_run : box17094_8_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_8_gram6_run0 :=
  box17094_8_gram6_run0_eq

def box17094_8_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_8_gram6_checked : box17094_8_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_8_gram6_run (by decide +kernel)

def box17094_8_gram0 : Tree 12 := .split 1 0xa6b7 4 7 (-131919912123289) box17094_8_gram1 box17094_8_gram6
private theorem box17094_8_gram0_checked : box17094_8_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_8_start = true :=
  Tree.checkToFrom_split_eq box17094_8_gram0_run box17094_8_gram0_left_eq box17094_8_gram0_right_eq box17094_8_gram1_checked box17094_8_gram6_checked

def box17094_8 : CoherenceTree 12 := .box box17094_8_gram0

theorem box17094_8_checked : box17094_8.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17094_8_gram0)
    box17094_8_start_eq box17094_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
