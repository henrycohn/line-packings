module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30485_0_start : Option (Grid 12) := box30485_0_startRows.map Grid.ofRows
private theorem box30485_0_start_eq : (some (angleStart row30485Pattern row30485Cuts (203787883138514, 204157319045446))) = box30485_0_start := by decide +kernel

private def box30485_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_start.bind (run row30485Orientation.signs 8 0x769496a7769496a7769496baa2747642))).map Grid.toRows)
private def box30485_0_gram0_run0 : Option (Grid 12) := box30485_0_gram0_run0Rows.map Grid.ofRows
private theorem box30485_0_gram0_run0_eq : (box30485_0_start.bind (run row30485Orientation.signs 8 0x769496a7769496a7769496baa2747642)) = box30485_0_gram0_run0 := by decide +kernel

private theorem box30485_0_gram0_run : box30485_0_start.bind (run row30485Orientation.signs 8 0x769496a7769496a7769496baa2747642) = box30485_0_gram0_run0 :=
  box30485_0_gram0_run0_eq

private def box30485_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram0_run0 0 0 5 6 (111320701832466) false).map Grid.toRows)
private def box30485_0_gram0_left : Option (Grid 12) := box30485_0_gram0_leftRows.map Grid.ofRows
private theorem box30485_0_gram0_left_eq : splitChild? row30485Orientation.signs box30485_0_gram0_run0 0 0 5 6 (111320701832466) false = box30485_0_gram0_left := by decide +kernel

private def box30485_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram0_run0 0 0 5 6 (111320701832466) true).map Grid.toRows)
private def box30485_0_gram0_right : Option (Grid 12) := box30485_0_gram0_rightRows.map Grid.ofRows
private theorem box30485_0_gram0_right_eq : splitChild? row30485Orientation.signs box30485_0_gram0_run0 0 0 5 6 (111320701832466) true = box30485_0_gram0_right := by decide +kernel

private def box30485_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061))).map Grid.toRows)
private def box30485_0_gram1_run0 : Option (Grid 12) := box30485_0_gram1_run0Rows.map Grid.ofRows
private theorem box30485_0_gram1_run0_eq : (box30485_0_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061)) = box30485_0_gram1_run0 := by decide +kernel

private theorem box30485_0_gram1_run : box30485_0_gram0_left.bind (run row30485Orientation.signs 6 0x4072b762b265706550625061) = box30485_0_gram1_run0 :=
  box30485_0_gram1_run0_eq

private def box30485_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram1_run0 0 0 4 5 (81456480238605) false).map Grid.toRows)
private def box30485_0_gram1_left : Option (Grid 12) := box30485_0_gram1_leftRows.map Grid.ofRows
private theorem box30485_0_gram1_left_eq : splitChild? row30485Orientation.signs box30485_0_gram1_run0 0 0 4 5 (81456480238605) false = box30485_0_gram1_left := by decide +kernel

private def box30485_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram1_run0 0 0 4 5 (81456480238605) true).map Grid.toRows)
private def box30485_0_gram1_right : Option (Grid 12) := box30485_0_gram1_rightRows.map Grid.ofRows
private theorem box30485_0_gram1_right_eq : splitChild? row30485Orientation.signs box30485_0_gram1_run0 0 0 4 5 (81456480238605) true = box30485_0_gram1_right := by decide +kernel

private def box30485_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram1_left.bind (run row30485Orientation.signs 1 0x9574))).map Grid.toRows)
private def box30485_0_gram2_run0 : Option (Grid 12) := box30485_0_gram2_run0Rows.map Grid.ofRows
private theorem box30485_0_gram2_run0_eq : (box30485_0_gram1_left.bind (run row30485Orientation.signs 1 0x9574)) = box30485_0_gram2_run0 := by decide +kernel

private theorem box30485_0_gram2_run : box30485_0_gram1_left.bind (run row30485Orientation.signs 1 0x9574) = box30485_0_gram2_run0 :=
  box30485_0_gram2_run0_eq

private def box30485_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram2_run0 0 0 5 6 (64902393225976) false).map Grid.toRows)
private def box30485_0_gram2_left : Option (Grid 12) := box30485_0_gram2_leftRows.map Grid.ofRows
private theorem box30485_0_gram2_left_eq : splitChild? row30485Orientation.signs box30485_0_gram2_run0 0 0 5 6 (64902393225976) false = box30485_0_gram2_left := by decide +kernel

private def box30485_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram2_run0 0 0 5 6 (64902393225976) true).map Grid.toRows)
private def box30485_0_gram2_right : Option (Grid 12) := box30485_0_gram2_rightRows.map Grid.ofRows
private theorem box30485_0_gram2_right_eq : splitChild? row30485Orientation.signs box30485_0_gram2_run0 0 0 5 6 (64902393225976) true = box30485_0_gram2_right := by decide +kernel

private def box30485_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram2_left.bind (run row30485Orientation.signs 2 0x60525061))).map Grid.toRows)
private def box30485_0_gram3_run0 : Option (Grid 12) := box30485_0_gram3_run0Rows.map Grid.ofRows
private theorem box30485_0_gram3_run0_eq : (box30485_0_gram2_left.bind (run row30485Orientation.signs 2 0x60525061)) = box30485_0_gram3_run0 := by decide +kernel

private theorem box30485_0_gram3_run : box30485_0_gram2_left.bind (run row30485Orientation.signs 2 0x60525061) = box30485_0_gram3_run0 :=
  box30485_0_gram3_run0_eq

def box30485_0_gram3 : Tree 12 := .close 2 0x60525061
private theorem box30485_0_gram3_checked : box30485_0_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_0_gram3_run (by decide +kernel)

private def box30485_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram2_right.bind (run row30485Orientation.signs 32 0x8793987398a287a2876298429742845192ba54b9a2b976a9b2a995b7ba97b497a297429792b696b5b475b7949274a964b4a295b792a7a29792b696b5b762816095b795b6b265))).map Grid.toRows)
private def box30485_0_gram4_run0 : Option (Grid 12) := box30485_0_gram4_run0Rows.map Grid.ofRows
private theorem box30485_0_gram4_run0_eq : (box30485_0_gram2_right.bind (run row30485Orientation.signs 32 0x8793987398a287a2876298429742845192ba54b9a2b976a9b2a995b7ba97b497a297429792b696b5b475b7949274a964b4a295b792a7a29792b696b5b762816095b795b6b265)) = box30485_0_gram4_run0 := by decide +kernel

private def box30485_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram4_run0.bind (run row30485Orientation.signs 3 0x8793987398a2))).map Grid.toRows)
private def box30485_0_gram4_run32 : Option (Grid 12) := box30485_0_gram4_run32Rows.map Grid.ofRows
private theorem box30485_0_gram4_run32_eq : (box30485_0_gram4_run0.bind (run row30485Orientation.signs 3 0x8793987398a2)) = box30485_0_gram4_run32 := by decide +kernel

private theorem box30485_0_gram4_run : box30485_0_gram2_right.bind (run row30485Orientation.signs 35 0x8793987398a287a2876298429742845192ba54b9a2b976a9b2a995b7ba97b497a297429792b696b5b475b7949274a964b4a295b792a7a29792b696b5b762816095b795b6b265) = box30485_0_gram4_run32 :=
  run_from_eq row30485Orientation.signs 32 3 0x8793987398a287a2876298429742845192ba54b9a2b976a9b2a995b7ba97b497a297429792b696b5b475b7949274a964b4a295b792a7a29792b696b5b762816095b795b6b265 box30485_0_gram4_run0_eq (box30485_0_gram4_run32_eq)

def box30485_0_gram4 : Tree 12 := .close 35 0x8793987398a287a2876298429742845192ba54b9a2b976a9b2a995b7ba97b497a297429792b696b5b475b7949274a964b4a295b792a7a29792b696b5b762816095b795b6b265
private theorem box30485_0_gram4_checked : box30485_0_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30485_0_gram4_run (by decide +kernel)

def box30485_0_gram2 : Tree 12 := .split 1 0x9574 5 6 (64902393225976) box30485_0_gram3 box30485_0_gram4
private theorem box30485_0_gram2_checked : box30485_0_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_0_gram2_run box30485_0_gram2_left_eq box30485_0_gram2_right_eq box30485_0_gram3_checked box30485_0_gram4_checked

private def box30485_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram1_right.bind (run row30485Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30485_0_gram5_run0 : Option (Grid 12) := box30485_0_gram5_run0Rows.map Grid.ofRows
private theorem box30485_0_gram5_run0_eq : (box30485_0_gram1_right.bind (run row30485Orientation.signs 1 0x5041)) = box30485_0_gram5_run0 := by decide +kernel

private theorem box30485_0_gram5_run : box30485_0_gram1_right.bind (run row30485Orientation.signs 1 0x5041) = box30485_0_gram5_run0 :=
  box30485_0_gram5_run0_eq

def box30485_0_gram5 : Tree 12 := .close 1 0x5041
private theorem box30485_0_gram5_checked : box30485_0_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_0_gram5_run (by decide +kernel)

def box30485_0_gram1 : Tree 12 := .split 6 0x4072b762b265706550625061 4 5 (81456480238605) box30485_0_gram2 box30485_0_gram5
private theorem box30485_0_gram1_checked : box30485_0_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_0_gram1_run box30485_0_gram1_left_eq box30485_0_gram1_right_eq box30485_0_gram2_checked box30485_0_gram5_checked

private def box30485_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram0_right.bind (run row30485Orientation.signs 2 0x95b65461))).map Grid.toRows)
private def box30485_0_gram6_run0 : Option (Grid 12) := box30485_0_gram6_run0Rows.map Grid.ofRows
private theorem box30485_0_gram6_run0_eq : (box30485_0_gram0_right.bind (run row30485Orientation.signs 2 0x95b65461)) = box30485_0_gram6_run0 := by decide +kernel

private theorem box30485_0_gram6_run : box30485_0_gram0_right.bind (run row30485Orientation.signs 2 0x95b65461) = box30485_0_gram6_run0 :=
  box30485_0_gram6_run0_eq

private def box30485_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram6_run0 0 0 4 5 (76511093463573) false).map Grid.toRows)
private def box30485_0_gram6_left : Option (Grid 12) := box30485_0_gram6_leftRows.map Grid.ofRows
private theorem box30485_0_gram6_left_eq : splitChild? row30485Orientation.signs box30485_0_gram6_run0 0 0 4 5 (76511093463573) false = box30485_0_gram6_left := by decide +kernel

private def box30485_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_0_gram6_run0 0 0 4 5 (76511093463573) true).map Grid.toRows)
private def box30485_0_gram6_right : Option (Grid 12) := box30485_0_gram6_rightRows.map Grid.ofRows
private theorem box30485_0_gram6_right_eq : splitChild? row30485Orientation.signs box30485_0_gram6_run0 0 0 4 5 (76511093463573) true = box30485_0_gram6_right := by decide +kernel

private def box30485_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram6_left.bind (run row30485Orientation.signs 13 0xb295b2659265957492749254756265b9549795b696b565a49574))).map Grid.toRows)
private def box30485_0_gram7_run0 : Option (Grid 12) := box30485_0_gram7_run0Rows.map Grid.ofRows
private theorem box30485_0_gram7_run0_eq : (box30485_0_gram6_left.bind (run row30485Orientation.signs 13 0xb295b2659265957492749254756265b9549795b696b565a49574)) = box30485_0_gram7_run0 := by decide +kernel

private theorem box30485_0_gram7_run : box30485_0_gram6_left.bind (run row30485Orientation.signs 13 0xb295b2659265957492749254756265b9549795b696b565a49574) = box30485_0_gram7_run0 :=
  box30485_0_gram7_run0_eq

def box30485_0_gram7 : Tree 12 := .close 13 0xb295b2659265957492749254756265b9549795b696b565a49574
private theorem box30485_0_gram7_checked : box30485_0_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30485_0_gram7_run (by decide +kernel)

private def box30485_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_0_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254))).map Grid.toRows)
private def box30485_0_gram8_run0 : Option (Grid 12) := box30485_0_gram8_run0Rows.map Grid.ofRows
private theorem box30485_0_gram8_run0_eq : (box30485_0_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254)) = box30485_0_gram8_run0 := by decide +kernel

private theorem box30485_0_gram8_run : box30485_0_gram6_right.bind (run row30485Orientation.signs 7 0xb2a9a29792b6b26565a492749254) = box30485_0_gram8_run0 :=
  box30485_0_gram8_run0_eq

def box30485_0_gram8 : Tree 12 := .close 7 0xb2a9a29792b6b26565a492749254
private theorem box30485_0_gram8_checked : box30485_0_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box30485_0_gram8_run (by decide +kernel)

def box30485_0_gram6 : Tree 12 := .split 2 0x95b65461 4 5 (76511093463573) box30485_0_gram7 box30485_0_gram8
private theorem box30485_0_gram6_checked : box30485_0_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_0_gram6_run box30485_0_gram6_left_eq box30485_0_gram6_right_eq box30485_0_gram7_checked box30485_0_gram8_checked

def box30485_0_gram0 : Tree 12 := .split 8 0x769496a7769496a7769496baa2747642 5 6 (111320701832466) box30485_0_gram1 box30485_0_gram6
private theorem box30485_0_gram0_checked : box30485_0_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_0_start = true :=
  Tree.checkToFrom_split_eq box30485_0_gram0_run box30485_0_gram0_left_eq box30485_0_gram0_right_eq box30485_0_gram1_checked box30485_0_gram6_checked

def box30485_0 : CoherenceTree 12 := .box box30485_0_gram0

theorem box30485_0_checked : box30485_0.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30485_0_gram0)
    box30485_0_start_eq box30485_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
