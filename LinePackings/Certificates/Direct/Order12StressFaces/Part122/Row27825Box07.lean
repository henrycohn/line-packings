module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27825_7_start : Option (Grid 12) := box27825_7_startRows.map Grid.ofRows
private theorem box27825_7_start_eq : (some (angleStart row27825Pattern row27825Cuts (206373934487043, 206743370393976))) = box27825_7_start := by decide +kernel

private def box27825_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_start.bind (run row27825Orientation.signs 11 0x321021505021a341a041a184918491b3b15270528271))).map Grid.toRows)
private def box27825_7_gram0_run0 : Option (Grid 12) := box27825_7_gram0_run0Rows.map Grid.ofRows
private theorem box27825_7_gram0_run0_eq : (box27825_7_start.bind (run row27825Orientation.signs 11 0x321021505021a341a041a184918491b3b15270528271)) = box27825_7_gram0_run0 := by decide +kernel

private theorem box27825_7_gram0_run : box27825_7_start.bind (run row27825Orientation.signs 11 0x321021505021a341a041a184918491b3b15270528271) = box27825_7_gram0_run0 :=
  box27825_7_gram0_run0_eq

private def box27825_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_run0 0 0 0 7 (113188284582429) false).map Grid.toRows)
private def box27825_7_gram0_left : Option (Grid 12) := box27825_7_gram0_leftRows.map Grid.ofRows
private theorem box27825_7_gram0_left_eq : splitChild? row27825Orientation.signs box27825_7_gram0_run0 0 0 0 7 (113188284582429) false = box27825_7_gram0_left := by decide +kernel

private def box27825_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_run0 0 0 0 7 (113188284582429) true).map Grid.toRows)
private def box27825_7_gram0_right : Option (Grid 12) := box27825_7_gram0_rightRows.map Grid.ofRows
private theorem box27825_7_gram0_right_eq : splitChild? row27825Orientation.signs box27825_7_gram0_run0 0 0 0 7 (113188284582429) true = box27825_7_gram0_right := by decide +kernel

private theorem box27825_7_gram1_run : box27825_7_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_7_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_7_gram0_left

private def box27825_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_left 0 0 0 8 (116139792878994) false).map Grid.toRows)
private def box27825_7_gram1_left : Option (Grid 12) := box27825_7_gram1_leftRows.map Grid.ofRows
private theorem box27825_7_gram1_left_eq : splitChild? row27825Orientation.signs box27825_7_gram0_left 0 0 0 8 (116139792878994) false = box27825_7_gram1_left := by decide +kernel

private def box27825_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_left 0 0 0 8 (116139792878994) true).map Grid.toRows)
private def box27825_7_gram1_right : Option (Grid 12) := box27825_7_gram1_rightRows.map Grid.ofRows
private theorem box27825_7_gram1_right_eq : splitChild? row27825Orientation.signs box27825_7_gram0_left 0 0 0 8 (116139792878994) true = box27825_7_gram1_right := by decide +kernel

private def box27825_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_7_gram2_run0 : Option (Grid 12) := box27825_7_gram2_run0Rows.map Grid.ofRows
private theorem box27825_7_gram2_run0_eq : (box27825_7_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_7_gram2_run0 := by decide +kernel

private theorem box27825_7_gram2_run : box27825_7_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_7_gram2_run0 :=
  box27825_7_gram2_run0_eq

private def box27825_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram2_run0 0 0 0 7 (67167443027604) false).map Grid.toRows)
private def box27825_7_gram2_left : Option (Grid 12) := box27825_7_gram2_leftRows.map Grid.ofRows
private theorem box27825_7_gram2_left_eq : splitChild? row27825Orientation.signs box27825_7_gram2_run0 0 0 0 7 (67167443027604) false = box27825_7_gram2_left := by decide +kernel

private def box27825_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram2_run0 0 0 0 7 (67167443027604) true).map Grid.toRows)
private def box27825_7_gram2_right : Option (Grid 12) := box27825_7_gram2_rightRows.map Grid.ofRows
private theorem box27825_7_gram2_right_eq : splitChild? row27825Orientation.signs box27825_7_gram2_run0 0 0 0 7 (67167443027604) true = box27825_7_gram2_right := by decide +kernel

private def box27825_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram2_left.bind (run row27825Orientation.signs 18 0xa08480a2a08282a180a1a281a081a821a180823021308120321082a1a2812130a0723270))).map Grid.toRows)
private def box27825_7_gram3_run0 : Option (Grid 12) := box27825_7_gram3_run0Rows.map Grid.ofRows
private theorem box27825_7_gram3_run0_eq : (box27825_7_gram2_left.bind (run row27825Orientation.signs 18 0xa08480a2a08282a180a1a281a081a821a180823021308120321082a1a2812130a0723270)) = box27825_7_gram3_run0 := by decide +kernel

private theorem box27825_7_gram3_run : box27825_7_gram2_left.bind (run row27825Orientation.signs 18 0xa08480a2a08282a180a1a281a081a821a180823021308120321082a1a2812130a0723270) = box27825_7_gram3_run0 :=
  box27825_7_gram3_run0_eq

def box27825_7_gram3 : Tree 12 := .close 18 0xa08480a2a08282a180a1a281a081a821a180823021308120321082a1a2812130a0723270
private theorem box27825_7_gram3_checked : box27825_7_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_7_gram3_run (by decide +kernel)

private def box27825_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281))).map Grid.toRows)
private def box27825_7_gram4_run0 : Option (Grid 12) := box27825_7_gram4_run0Rows.map Grid.ofRows
private theorem box27825_7_gram4_run0_eq : (box27825_7_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281)) = box27825_7_gram4_run0 := by decide +kernel

private theorem box27825_7_gram4_run : box27825_7_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281) = box27825_7_gram4_run0 :=
  box27825_7_gram4_run0_eq

def box27825_7_gram4 : Tree 12 := .close 2 0xa072a281
private theorem box27825_7_gram4_checked : box27825_7_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_7_gram4_run (by decide +kernel)

def box27825_7_gram2 : Tree 12 := .split 1 0xa081 0 7 (67167443027604) box27825_7_gram3 box27825_7_gram4
private theorem box27825_7_gram2_checked : box27825_7_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_7_gram2_run box27825_7_gram2_left_eq box27825_7_gram2_right_eq box27825_7_gram3_checked box27825_7_gram4_checked

private theorem box27825_7_gram5_run : box27825_7_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_7_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_7_gram1_right

private def box27825_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram1_right 0 0 0 7 (67167443027604) false).map Grid.toRows)
private def box27825_7_gram5_left : Option (Grid 12) := box27825_7_gram5_leftRows.map Grid.ofRows
private theorem box27825_7_gram5_left_eq : splitChild? row27825Orientation.signs box27825_7_gram1_right 0 0 0 7 (67167443027604) false = box27825_7_gram5_left := by decide +kernel

private def box27825_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram1_right 0 0 0 7 (67167443027604) true).map Grid.toRows)
private def box27825_7_gram5_right : Option (Grid 12) := box27825_7_gram5_rightRows.map Grid.ofRows
private theorem box27825_7_gram5_right_eq : splitChild? row27825Orientation.signs box27825_7_gram1_right 0 0 0 7 (67167443027604) true = box27825_7_gram5_right := by decide +kernel

private def box27825_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram5_left.bind (run row27825Orientation.signs 15 0x908380a7a08480a7a0848073a03173203210a372a2812130a07232707320))).map Grid.toRows)
private def box27825_7_gram6_run0 : Option (Grid 12) := box27825_7_gram6_run0Rows.map Grid.ofRows
private theorem box27825_7_gram6_run0_eq : (box27825_7_gram5_left.bind (run row27825Orientation.signs 15 0x908380a7a08480a7a0848073a03173203210a372a2812130a07232707320)) = box27825_7_gram6_run0 := by decide +kernel

private theorem box27825_7_gram6_run : box27825_7_gram5_left.bind (run row27825Orientation.signs 15 0x908380a7a08480a7a0848073a03173203210a372a2812130a07232707320) = box27825_7_gram6_run0 :=
  box27825_7_gram6_run0_eq

private def box27825_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram6_run0 0 0 0 8 (151335800407244) false).map Grid.toRows)
private def box27825_7_gram6_left : Option (Grid 12) := box27825_7_gram6_leftRows.map Grid.ofRows
private theorem box27825_7_gram6_left_eq : splitChild? row27825Orientation.signs box27825_7_gram6_run0 0 0 0 8 (151335800407244) false = box27825_7_gram6_left := by decide +kernel

private def box27825_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram6_run0 0 0 0 8 (151335800407244) true).map Grid.toRows)
private def box27825_7_gram6_right : Option (Grid 12) := box27825_7_gram6_rightRows.map Grid.ofRows
private theorem box27825_7_gram6_right_eq : splitChild? row27825Orientation.signs box27825_7_gram6_run0 0 0 0 8 (151335800407244) true = box27825_7_gram6_right := by decide +kernel

private def box27825_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram6_left.bind (run row27825Orientation.signs 8 0xa84040a880a4a084408184a0a8408130))).map Grid.toRows)
private def box27825_7_gram7_run0 : Option (Grid 12) := box27825_7_gram7_run0Rows.map Grid.ofRows
private theorem box27825_7_gram7_run0_eq : (box27825_7_gram6_left.bind (run row27825Orientation.signs 8 0xa84040a880a4a084408184a0a8408130)) = box27825_7_gram7_run0 := by decide +kernel

private theorem box27825_7_gram7_run : box27825_7_gram6_left.bind (run row27825Orientation.signs 8 0xa84040a880a4a084408184a0a8408130) = box27825_7_gram7_run0 :=
  box27825_7_gram7_run0_eq

def box27825_7_gram7 : Tree 12 := .close 8 0xa84040a880a4a084408184a0a8408130
private theorem box27825_7_gram7_checked : box27825_7_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27825_7_gram7_run (by decide +kernel)

private def box27825_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram6_right.bind (run row27825Orientation.signs 7 0xa84040a880a7a087a0848490a870))).map Grid.toRows)
private def box27825_7_gram8_run0 : Option (Grid 12) := box27825_7_gram8_run0Rows.map Grid.ofRows
private theorem box27825_7_gram8_run0_eq : (box27825_7_gram6_right.bind (run row27825Orientation.signs 7 0xa84040a880a7a087a0848490a870)) = box27825_7_gram8_run0 := by decide +kernel

private theorem box27825_7_gram8_run : box27825_7_gram6_right.bind (run row27825Orientation.signs 7 0xa84040a880a7a087a0848490a870) = box27825_7_gram8_run0 :=
  box27825_7_gram8_run0_eq

def box27825_7_gram8 : Tree 12 := .close 7 0xa84040a880a7a087a0848490a870
private theorem box27825_7_gram8_checked : box27825_7_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27825_7_gram8_run (by decide +kernel)

def box27825_7_gram6 : Tree 12 := .split 15 0x908380a7a08480a7a0848073a03173203210a372a2812130a07232707320 0 8 (151335800407244) box27825_7_gram7 box27825_7_gram8
private theorem box27825_7_gram6_checked : box27825_7_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27825_7_gram6_run box27825_7_gram6_left_eq box27825_7_gram6_right_eq box27825_7_gram7_checked box27825_7_gram8_checked

private def box27825_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram5_right.bind (run row27825Orientation.signs 14 0x108481938093408343918091908191a04380a94080a4a072a2818270))).map Grid.toRows)
private def box27825_7_gram9_run0 : Option (Grid 12) := box27825_7_gram9_run0Rows.map Grid.ofRows
private theorem box27825_7_gram9_run0_eq : (box27825_7_gram5_right.bind (run row27825Orientation.signs 14 0x108481938093408343918091908191a04380a94080a4a072a2818270)) = box27825_7_gram9_run0 := by decide +kernel

private theorem box27825_7_gram9_run : box27825_7_gram5_right.bind (run row27825Orientation.signs 14 0x108481938093408343918091908191a04380a94080a4a072a2818270) = box27825_7_gram9_run0 :=
  box27825_7_gram9_run0_eq

def box27825_7_gram9 : Tree 12 := .close 14 0x108481938093408343918091908191a04380a94080a4a072a2818270
private theorem box27825_7_gram9_checked : box27825_7_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_7_gram9_run (by decide +kernel)

def box27825_7_gram5 : Tree 12 := .split 0 0x0 0 7 (67167443027604) box27825_7_gram6 box27825_7_gram9
private theorem box27825_7_gram5_checked : box27825_7_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_7_gram5_run box27825_7_gram5_left_eq box27825_7_gram5_right_eq box27825_7_gram6_checked box27825_7_gram9_checked

def box27825_7_gram1 : Tree 12 := .split 0 0x0 0 8 (116139792878994) box27825_7_gram2 box27825_7_gram5
private theorem box27825_7_gram1_checked : box27825_7_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_7_gram1_run box27825_7_gram1_left_eq box27825_7_gram1_right_eq box27825_7_gram2_checked box27825_7_gram5_checked

private theorem box27825_7_gram10_run : box27825_7_gram0_right.bind (run row27825Orientation.signs 0 0x0) = box27825_7_gram0_right :=
  run_from_zero row27825Orientation.signs 0 box27825_7_gram0_right

private def box27825_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_right 0 0 0 8 (116139792878994) false).map Grid.toRows)
private def box27825_7_gram10_left : Option (Grid 12) := box27825_7_gram10_leftRows.map Grid.ofRows
private theorem box27825_7_gram10_left_eq : splitChild? row27825Orientation.signs box27825_7_gram0_right 0 0 0 8 (116139792878994) false = box27825_7_gram10_left := by decide +kernel

private def box27825_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram0_right 0 0 0 8 (116139792878994) true).map Grid.toRows)
private def box27825_7_gram10_right : Option (Grid 12) := box27825_7_gram10_rightRows.map Grid.ofRows
private theorem box27825_7_gram10_right_eq : splitChild? row27825Orientation.signs box27825_7_gram0_right 0 0 0 8 (116139792878994) true = box27825_7_gram10_right := by decide +kernel

private def box27825_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram10_left.bind (run row27825Orientation.signs 25 0x8041803181a040a880a4a072a28121508230321040a850a7a072a28121508230321050a7a072a281215050a7a072a281a081))).map Grid.toRows)
private def box27825_7_gram11_run0 : Option (Grid 12) := box27825_7_gram11_run0Rows.map Grid.ofRows
private theorem box27825_7_gram11_run0_eq : (box27825_7_gram10_left.bind (run row27825Orientation.signs 25 0x8041803181a040a880a4a072a28121508230321040a850a7a072a28121508230321050a7a072a281215050a7a072a281a081)) = box27825_7_gram11_run0 := by decide +kernel

private theorem box27825_7_gram11_run : box27825_7_gram10_left.bind (run row27825Orientation.signs 25 0x8041803181a040a880a4a072a28121508230321040a850a7a072a28121508230321050a7a072a281215050a7a072a281a081) = box27825_7_gram11_run0 :=
  box27825_7_gram11_run0_eq

def box27825_7_gram11 : Tree 12 := .close 25 0x8041803181a040a880a4a072a28121508230321040a850a7a072a28121508230321050a7a072a281215050a7a072a281a081
private theorem box27825_7_gram11_checked : box27825_7_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27825_7_gram11_run (by decide +kernel)

private theorem box27825_7_gram12_run : box27825_7_gram10_right.bind (run row27825Orientation.signs 0 0x0) = box27825_7_gram10_right :=
  run_from_zero row27825Orientation.signs 0 box27825_7_gram10_right

private def box27825_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram10_right 0 0 0 7 (159209126137253) false).map Grid.toRows)
private def box27825_7_gram12_left : Option (Grid 12) := box27825_7_gram12_leftRows.map Grid.ofRows
private theorem box27825_7_gram12_left_eq : splitChild? row27825Orientation.signs box27825_7_gram10_right 0 0 0 7 (159209126137253) false = box27825_7_gram12_left := by decide +kernel

private def box27825_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_7_gram10_right 0 0 0 7 (159209126137253) true).map Grid.toRows)
private def box27825_7_gram12_right : Option (Grid 12) := box27825_7_gram12_rightRows.map Grid.ofRows
private theorem box27825_7_gram12_right_eq : splitChild? row27825Orientation.signs box27825_7_gram10_right 0 0 0 7 (159209126137253) true = box27825_7_gram12_right := by decide +kernel

private def box27825_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram12_left.bind (run row27825Orientation.signs 13 0xa084a072a0918091a281908191a08270a94080a4a072a2818270))).map Grid.toRows)
private def box27825_7_gram13_run0 : Option (Grid 12) := box27825_7_gram13_run0Rows.map Grid.ofRows
private theorem box27825_7_gram13_run0_eq : (box27825_7_gram12_left.bind (run row27825Orientation.signs 13 0xa084a072a0918091a281908191a08270a94080a4a072a2818270)) = box27825_7_gram13_run0 := by decide +kernel

private theorem box27825_7_gram13_run : box27825_7_gram12_left.bind (run row27825Orientation.signs 13 0xa084a072a0918091a281908191a08270a94080a4a072a2818270) = box27825_7_gram13_run0 :=
  box27825_7_gram13_run0_eq

def box27825_7_gram13 : Tree 12 := .close 13 0xa084a072a0918091a281908191a08270a94080a4a072a2818270
private theorem box27825_7_gram13_checked : box27825_7_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27825_7_gram13_run (by decide +kernel)

private def box27825_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_7_gram12_right.bind (run row27825Orientation.signs 17 0x1093908380729152705282a1a27192319230213071205210321021a7a28171908270))).map Grid.toRows)
private def box27825_7_gram14_run0 : Option (Grid 12) := box27825_7_gram14_run0Rows.map Grid.ofRows
private theorem box27825_7_gram14_run0_eq : (box27825_7_gram12_right.bind (run row27825Orientation.signs 17 0x1093908380729152705282a1a27192319230213071205210321021a7a28171908270)) = box27825_7_gram14_run0 := by decide +kernel

private theorem box27825_7_gram14_run : box27825_7_gram12_right.bind (run row27825Orientation.signs 17 0x1093908380729152705282a1a27192319230213071205210321021a7a28171908270) = box27825_7_gram14_run0 :=
  box27825_7_gram14_run0_eq

def box27825_7_gram14 : Tree 12 := .close 17 0x1093908380729152705282a1a27192319230213071205210321021a7a28171908270
private theorem box27825_7_gram14_checked : box27825_7_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27825_7_gram14_run (by decide +kernel)

def box27825_7_gram12 : Tree 12 := .split 0 0x0 0 7 (159209126137253) box27825_7_gram13 box27825_7_gram14
private theorem box27825_7_gram12_checked : box27825_7_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27825_7_gram12_run box27825_7_gram12_left_eq box27825_7_gram12_right_eq box27825_7_gram13_checked box27825_7_gram14_checked

def box27825_7_gram10 : Tree 12 := .split 0 0x0 0 8 (116139792878994) box27825_7_gram11 box27825_7_gram12
private theorem box27825_7_gram10_checked : box27825_7_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_7_gram10_run box27825_7_gram10_left_eq box27825_7_gram10_right_eq box27825_7_gram11_checked box27825_7_gram12_checked

def box27825_7_gram0 : Tree 12 := .split 11 0x321021505021a341a041a184918491b3b15270528271 0 7 (113188284582429) box27825_7_gram1 box27825_7_gram10
private theorem box27825_7_gram0_checked : box27825_7_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_7_start = true :=
  Tree.checkToFrom_split_eq box27825_7_gram0_run box27825_7_gram0_left_eq box27825_7_gram0_right_eq box27825_7_gram1_checked box27825_7_gram10_checked

def box27825_7 : CoherenceTree 12 := .box box27825_7_gram0

theorem box27825_7_checked : box27825_7.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27825_7_gram0)
    box27825_7_start_eq box27825_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
