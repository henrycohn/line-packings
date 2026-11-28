module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27825_0_start : Option (Grid 12) := box27825_0_startRows.map Grid.ofRows
private theorem box27825_0_start_eq : (some (angleStart row27825Pattern row27825Cuts (203787883138514, 204157319045446))) = box27825_0_start := by decide +kernel

private def box27825_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_start.bind (run row27825Orientation.signs 7 0x3210a2812150a084a0415021a184))).map Grid.toRows)
private def box27825_0_gram0_run0 : Option (Grid 12) := box27825_0_gram0_run0Rows.map Grid.ofRows
private theorem box27825_0_gram0_run0_eq : (box27825_0_start.bind (run row27825Orientation.signs 7 0x3210a2812150a084a0415021a184)) = box27825_0_gram0_run0 := by decide +kernel

private theorem box27825_0_gram0_run : box27825_0_start.bind (run row27825Orientation.signs 7 0x3210a2812150a084a0415021a184) = box27825_0_gram0_run0 :=
  box27825_0_gram0_run0_eq

private def box27825_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box27825_0_gram0_left : Option (Grid 12) := box27825_0_gram0_leftRows.map Grid.ofRows
private theorem box27825_0_gram0_left_eq : splitChild? row27825Orientation.signs box27825_0_gram0_run0 0 0 0 7 (108883598559678) false = box27825_0_gram0_left := by decide +kernel

private def box27825_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box27825_0_gram0_right : Option (Grid 12) := box27825_0_gram0_rightRows.map Grid.ofRows
private theorem box27825_0_gram0_right_eq : splitChild? row27825Orientation.signs box27825_0_gram0_run0 0 0 0 7 (108883598559678) true = box27825_0_gram0_right := by decide +kernel

private def box27825_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_gram0_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_0_gram1_run0 : Option (Grid 12) := box27825_0_gram1_run0Rows.map Grid.ofRows
private theorem box27825_0_gram1_run0_eq : (box27825_0_gram0_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_0_gram1_run0 := by decide +kernel

private theorem box27825_0_gram1_run : box27825_0_gram0_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_0_gram1_run0 :=
  box27825_0_gram1_run0_eq

private def box27825_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram1_run0 0 0 0 8 (111320701832466) false).map Grid.toRows)
private def box27825_0_gram1_left : Option (Grid 12) := box27825_0_gram1_leftRows.map Grid.ofRows
private theorem box27825_0_gram1_left_eq : splitChild? row27825Orientation.signs box27825_0_gram1_run0 0 0 0 8 (111320701832466) false = box27825_0_gram1_left := by decide +kernel

private def box27825_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram1_run0 0 0 0 8 (111320701832466) true).map Grid.toRows)
private def box27825_0_gram1_right : Option (Grid 12) := box27825_0_gram1_rightRows.map Grid.ofRows
private theorem box27825_0_gram1_right_eq : splitChild? row27825Orientation.signs box27825_0_gram1_run0 0 0 0 8 (111320701832466) true = box27825_0_gram1_right := by decide +kernel

private def box27825_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_gram1_left.bind (run row27825Orientation.signs 22 0x80a4a084a08282a180a1a821a180823021308120321082a1a2813280a840213040a882a03280a84082a0a081))).map Grid.toRows)
private def box27825_0_gram2_run0 : Option (Grid 12) := box27825_0_gram2_run0Rows.map Grid.ofRows
private theorem box27825_0_gram2_run0_eq : (box27825_0_gram1_left.bind (run row27825Orientation.signs 22 0x80a4a084a08282a180a1a821a180823021308120321082a1a2813280a840213040a882a03280a84082a0a081)) = box27825_0_gram2_run0 := by decide +kernel

private theorem box27825_0_gram2_run : box27825_0_gram1_left.bind (run row27825Orientation.signs 22 0x80a4a084a08282a180a1a821a180823021308120321082a1a2813280a840213040a882a03280a84082a0a081) = box27825_0_gram2_run0 :=
  box27825_0_gram2_run0_eq

def box27825_0_gram2 : Tree 12 := .close 22 0x80a4a084a08282a180a1a821a180823021308120321082a1a2813280a840213040a882a03280a84082a0a081
private theorem box27825_0_gram2_checked : box27825_0_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27825_0_gram2_run (by decide +kernel)

private theorem box27825_0_gram3_run : box27825_0_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_0_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_0_gram1_right

private def box27825_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram1_right 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27825_0_gram3_left : Option (Grid 12) := box27825_0_gram3_leftRows.map Grid.ofRows
private theorem box27825_0_gram3_left_eq : splitChild? row27825Orientation.signs box27825_0_gram1_right 0 0 0 7 (61246738316794) false = box27825_0_gram3_left := by decide +kernel

private def box27825_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_0_gram1_right 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27825_0_gram3_right : Option (Grid 12) := box27825_0_gram3_rightRows.map Grid.ofRows
private theorem box27825_0_gram3_right_eq : splitChild? row27825Orientation.signs box27825_0_gram1_right 0 0 0 7 (61246738316794) true = box27825_0_gram3_right := by decide +kernel

private def box27825_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_gram3_left.bind (run row27825Orientation.signs 7 0xa84040a880a7a0848073a0727320))).map Grid.toRows)
private def box27825_0_gram4_run0 : Option (Grid 12) := box27825_0_gram4_run0Rows.map Grid.ofRows
private theorem box27825_0_gram4_run0_eq : (box27825_0_gram3_left.bind (run row27825Orientation.signs 7 0xa84040a880a7a0848073a0727320)) = box27825_0_gram4_run0 := by decide +kernel

private theorem box27825_0_gram4_run : box27825_0_gram3_left.bind (run row27825Orientation.signs 7 0xa84040a880a7a0848073a0727320) = box27825_0_gram4_run0 :=
  box27825_0_gram4_run0_eq

def box27825_0_gram4 : Tree 12 := .close 7 0xa84040a880a7a0848073a0727320
private theorem box27825_0_gram4_checked : box27825_0_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27825_0_gram4_run (by decide +kernel)

private def box27825_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_gram3_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_0_gram5_run0 : Option (Grid 12) := box27825_0_gram5_run0Rows.map Grid.ofRows
private theorem box27825_0_gram5_run0_eq : (box27825_0_gram3_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_0_gram5_run0 := by decide +kernel

private theorem box27825_0_gram5_run : box27825_0_gram3_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_0_gram5_run0 :=
  box27825_0_gram5_run0_eq

def box27825_0_gram5 : Tree 12 := .close 1 0xa072
private theorem box27825_0_gram5_checked : box27825_0_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27825_0_gram5_run (by decide +kernel)

def box27825_0_gram3 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27825_0_gram4 box27825_0_gram5
private theorem box27825_0_gram3_checked : box27825_0_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_0_gram3_run box27825_0_gram3_left_eq box27825_0_gram3_right_eq box27825_0_gram4_checked box27825_0_gram5_checked

def box27825_0_gram1 : Tree 12 := .split 1 0xa072 0 8 (111320701832466) box27825_0_gram2 box27825_0_gram3
private theorem box27825_0_gram1_checked : box27825_0_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_0_gram1_run box27825_0_gram1_left_eq box27825_0_gram1_right_eq box27825_0_gram2_checked box27825_0_gram3_checked

private def box27825_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_0_gram0_right.bind (run row27825Orientation.signs 5 0x908484a0a84080a4a072))).map Grid.toRows)
private def box27825_0_gram6_run0 : Option (Grid 12) := box27825_0_gram6_run0Rows.map Grid.ofRows
private theorem box27825_0_gram6_run0_eq : (box27825_0_gram0_right.bind (run row27825Orientation.signs 5 0x908484a0a84080a4a072)) = box27825_0_gram6_run0 := by decide +kernel

private theorem box27825_0_gram6_run : box27825_0_gram0_right.bind (run row27825Orientation.signs 5 0x908484a0a84080a4a072) = box27825_0_gram6_run0 :=
  box27825_0_gram6_run0_eq

def box27825_0_gram6 : Tree 12 := .close 5 0x908484a0a84080a4a072
private theorem box27825_0_gram6_checked : box27825_0_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27825_0_gram6_run (by decide +kernel)

def box27825_0_gram0 : Tree 12 := .split 7 0x3210a2812150a084a0415021a184 0 7 (108883598559678) box27825_0_gram1 box27825_0_gram6
private theorem box27825_0_gram0_checked : box27825_0_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_0_start = true :=
  Tree.checkToFrom_split_eq box27825_0_gram0_run box27825_0_gram0_left_eq box27825_0_gram0_right_eq box27825_0_gram1_checked box27825_0_gram6_checked

def box27825_0 : CoherenceTree 12 := .box box27825_0_gram0

theorem box27825_0_checked : box27825_0.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27825_0_gram0)
    box27825_0_start_eq box27825_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
