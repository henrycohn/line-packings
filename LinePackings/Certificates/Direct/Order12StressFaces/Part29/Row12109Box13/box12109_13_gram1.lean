module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.Bounds

/-! # Gram checks for row 12109 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280))).map Grid.toRows)
private def box12109_13_gram1_run0 : Option (Grid 12) := box12109_13_gram1_run0Rows.map Grid.ofRows
private theorem box12109_13_gram1_run0_eq : (box12109_13_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280)) = box12109_13_gram1_run0 := by decide +kernel

private theorem box12109_13_gram1_run : box12109_13_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280) = box12109_13_gram1_run0 :=
  box12109_13_gram1_run0_eq

private def box12109_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram1_run0 0 0 2 3 (78097984525596) false).map Grid.toRows)
private def box12109_13_gram1_left : Option (Grid 12) := box12109_13_gram1_leftRows.map Grid.ofRows
private theorem box12109_13_gram1_left_eq : splitChild? row12109Orientation.signs box12109_13_gram1_run0 0 0 2 3 (78097984525596) false = box12109_13_gram1_left := by decide +kernel

private def box12109_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram1_run0 0 0 2 3 (78097984525596) true).map Grid.toRows)
private def box12109_13_gram1_right : Option (Grid 12) := box12109_13_gram1_rightRows.map Grid.ofRows
private theorem box12109_13_gram1_right_eq : splitChild? row12109Orientation.signs box12109_13_gram1_run0 0 0 2 3 (78097984525596) true = box12109_13_gram1_right := by decide +kernel

private theorem box12109_13_gram2_run : box12109_13_gram1_left.bind (run row12109Orientation.signs 0 0x0) = box12109_13_gram1_left :=
  run_from_zero row12109Orientation.signs 0 box12109_13_gram1_left

private def box12109_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram1_left 0 0 2 8 (-163640562402262) false).map Grid.toRows)
private def box12109_13_gram2_left : Option (Grid 12) := box12109_13_gram2_leftRows.map Grid.ofRows
private theorem box12109_13_gram2_left_eq : splitChild? row12109Orientation.signs box12109_13_gram1_left 0 0 2 8 (-163640562402262) false = box12109_13_gram2_left := by decide +kernel

private def box12109_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram1_left 0 0 2 8 (-163640562402262) true).map Grid.toRows)
private def box12109_13_gram2_right : Option (Grid 12) := box12109_13_gram2_rightRows.map Grid.ofRows
private theorem box12109_13_gram2_right_eq : splitChild? row12109Orientation.signs box12109_13_gram1_left 0 0 2 8 (-163640562402262) true = box12109_13_gram2_right := by decide +kernel

private theorem box12109_13_gram3_run : box12109_13_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_13_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_13_gram2_left

private def box12109_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram2_left 0 0 2 8 (-186300274118918) false).map Grid.toRows)
private def box12109_13_gram3_left : Option (Grid 12) := box12109_13_gram3_leftRows.map Grid.ofRows
private theorem box12109_13_gram3_left_eq : splitChild? row12109Orientation.signs box12109_13_gram2_left 0 0 2 8 (-186300274118918) false = box12109_13_gram3_left := by decide +kernel

private def box12109_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram2_left 0 0 2 8 (-186300274118918) true).map Grid.toRows)
private def box12109_13_gram3_right : Option (Grid 12) := box12109_13_gram3_rightRows.map Grid.ofRows
private theorem box12109_13_gram3_right_eq : splitChild? row12109Orientation.signs box12109_13_gram2_left 0 0 2 8 (-186300274118918) true = box12109_13_gram3_right := by decide +kernel

private def box12109_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram3_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_13_gram4_run0 : Option (Grid 12) := box12109_13_gram4_run0Rows.map Grid.ofRows
private theorem box12109_13_gram4_run0_eq : (box12109_13_gram3_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_13_gram4_run0 := by decide +kernel

private theorem box12109_13_gram4_run : box12109_13_gram3_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_13_gram4_run0 :=
  box12109_13_gram4_run0_eq

def box12109_13_gram4 : Tree 12 := .close 1 0x8120
private theorem box12109_13_gram4_checked : box12109_13_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram4_run (by decide +kernel)

private theorem box12109_13_gram5_run : box12109_13_gram3_right.bind (run row12109Orientation.signs 0 0x0) = box12109_13_gram3_right :=
  run_from_zero row12109Orientation.signs 0 box12109_13_gram3_right

private def box12109_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram3_right 0 0 2 3 (47806418155977) false).map Grid.toRows)
private def box12109_13_gram5_left : Option (Grid 12) := box12109_13_gram5_leftRows.map Grid.ofRows
private theorem box12109_13_gram5_left_eq : splitChild? row12109Orientation.signs box12109_13_gram3_right 0 0 2 3 (47806418155977) false = box12109_13_gram5_left := by decide +kernel

private def box12109_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram3_right 0 0 2 3 (47806418155977) true).map Grid.toRows)
private def box12109_13_gram5_right : Option (Grid 12) := box12109_13_gram5_rightRows.map Grid.ofRows
private theorem box12109_13_gram5_right_eq : splitChild? row12109Orientation.signs box12109_13_gram3_right 0 0 2 3 (47806418155977) true = box12109_13_gram5_right := by decide +kernel

private def box12109_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram5_left.bind (run row12109Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12109_13_gram6_run0 : Option (Grid 12) := box12109_13_gram6_run0Rows.map Grid.ofRows
private theorem box12109_13_gram6_run0_eq : (box12109_13_gram5_left.bind (run row12109Orientation.signs 2 0x72832130)) = box12109_13_gram6_run0 := by decide +kernel

private theorem box12109_13_gram6_run : box12109_13_gram5_left.bind (run row12109Orientation.signs 2 0x72832130) = box12109_13_gram6_run0 :=
  box12109_13_gram6_run0_eq

private def box12109_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram6_run0 0 0 2 8 (-174970418260590) false).map Grid.toRows)
private def box12109_13_gram6_left : Option (Grid 12) := box12109_13_gram6_leftRows.map Grid.ofRows
private theorem box12109_13_gram6_left_eq : splitChild? row12109Orientation.signs box12109_13_gram6_run0 0 0 2 8 (-174970418260590) false = box12109_13_gram6_left := by decide +kernel

private def box12109_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram6_run0 0 0 2 8 (-174970418260590) true).map Grid.toRows)
private def box12109_13_gram6_right : Option (Grid 12) := box12109_13_gram6_rightRows.map Grid.ofRows
private theorem box12109_13_gram6_right_eq : splitChild? row12109Orientation.signs box12109_13_gram6_run0 0 0 2 8 (-174970418260590) true = box12109_13_gram6_right := by decide +kernel

private def box12109_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram6_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_13_gram7_run0 : Option (Grid 12) := box12109_13_gram7_run0Rows.map Grid.ofRows
private theorem box12109_13_gram7_run0_eq : (box12109_13_gram6_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_13_gram7_run0 := by decide +kernel

private theorem box12109_13_gram7_run : box12109_13_gram6_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_13_gram7_run0 :=
  box12109_13_gram7_run0_eq

def box12109_13_gram7 : Tree 12 := .close 1 0x8120
private theorem box12109_13_gram7_checked : box12109_13_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram7_run (by decide +kernel)

private def box12109_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram6_right.bind (run row12109Orientation.signs 18 0x76b2b27676b2b27676b2b27676b26120b276a25376b2605292b672b6b285658253825082))).map Grid.toRows)
private def box12109_13_gram8_run0 : Option (Grid 12) := box12109_13_gram8_run0Rows.map Grid.ofRows
private theorem box12109_13_gram8_run0_eq : (box12109_13_gram6_right.bind (run row12109Orientation.signs 18 0x76b2b27676b2b27676b2b27676b26120b276a25376b2605292b672b6b285658253825082)) = box12109_13_gram8_run0 := by decide +kernel

private theorem box12109_13_gram8_run : box12109_13_gram6_right.bind (run row12109Orientation.signs 18 0x76b2b27676b2b27676b2b27676b26120b276a25376b2605292b672b6b285658253825082) = box12109_13_gram8_run0 :=
  box12109_13_gram8_run0_eq

private def box12109_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram8_run0 0 0 2 3 (37744355129152) false).map Grid.toRows)
private def box12109_13_gram8_left : Option (Grid 12) := box12109_13_gram8_leftRows.map Grid.ofRows
private theorem box12109_13_gram8_left_eq : splitChild? row12109Orientation.signs box12109_13_gram8_run0 0 0 2 3 (37744355129152) false = box12109_13_gram8_left := by decide +kernel

private def box12109_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram8_run0 0 0 2 3 (37744355129152) true).map Grid.toRows)
private def box12109_13_gram8_right : Option (Grid 12) := box12109_13_gram8_rightRows.map Grid.ofRows
private theorem box12109_13_gram8_right_eq : splitChild? row12109Orientation.signs box12109_13_gram8_run0 0 0 2 3 (37744355129152) true = box12109_13_gram8_right := by decide +kernel

private def box12109_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram8_left.bind (run row12109Orientation.signs 28 0x719691a4a132613276baa9b7a6b776b263b2b372a3726372b962a6329271b276619491747283a2535382a372637291726172713292712130))).map Grid.toRows)
private def box12109_13_gram9_run0 : Option (Grid 12) := box12109_13_gram9_run0Rows.map Grid.ofRows
private theorem box12109_13_gram9_run0_eq : (box12109_13_gram8_left.bind (run row12109Orientation.signs 28 0x719691a4a132613276baa9b7a6b776b263b2b372a3726372b962a6329271b276619491747283a2535382a372637291726172713292712130)) = box12109_13_gram9_run0 := by decide +kernel

private theorem box12109_13_gram9_run : box12109_13_gram8_left.bind (run row12109Orientation.signs 28 0x719691a4a132613276baa9b7a6b776b263b2b372a3726372b962a6329271b276619491747283a2535382a372637291726172713292712130) = box12109_13_gram9_run0 :=
  box12109_13_gram9_run0_eq

def box12109_13_gram9 : Tree 12 := .close 28 0x719691a4a132613276baa9b7a6b776b263b2b372a3726372b962a6329271b276619491747283a2535382a372637291726172713292712130
private theorem box12109_13_gram9_checked : box12109_13_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram9_run (by decide +kernel)

private def box12109_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram8_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_13_gram10_run0 : Option (Grid 12) := box12109_13_gram10_run0Rows.map Grid.ofRows
private theorem box12109_13_gram10_run0_eq : (box12109_13_gram8_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_13_gram10_run0 := by decide +kernel

private theorem box12109_13_gram10_run : box12109_13_gram8_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_13_gram10_run0 :=
  box12109_13_gram10_run0_eq

def box12109_13_gram10 : Tree 12 := .close 1 0x8032
private theorem box12109_13_gram10_checked : box12109_13_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram10_run (by decide +kernel)

def box12109_13_gram8 : Tree 12 := .split 18 0x76b2b27676b2b27676b2b27676b26120b276a25376b2605292b672b6b285658253825082 2 3 (37744355129152) box12109_13_gram9 box12109_13_gram10
private theorem box12109_13_gram8_checked : box12109_13_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram8_run box12109_13_gram8_left_eq box12109_13_gram8_right_eq box12109_13_gram9_checked box12109_13_gram10_checked

def box12109_13_gram6 : Tree 12 := .split 2 0x72832130 2 8 (-174970418260590) box12109_13_gram7 box12109_13_gram8
private theorem box12109_13_gram6_checked : box12109_13_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram6_run box12109_13_gram6_left_eq box12109_13_gram6_right_eq box12109_13_gram7_checked box12109_13_gram8_checked

private def box12109_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram5_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_13_gram11_run0 : Option (Grid 12) := box12109_13_gram11_run0Rows.map Grid.ofRows
private theorem box12109_13_gram11_run0_eq : (box12109_13_gram5_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_13_gram11_run0 := by decide +kernel

private theorem box12109_13_gram11_run : box12109_13_gram5_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_13_gram11_run0 :=
  box12109_13_gram11_run0_eq

def box12109_13_gram11 : Tree 12 := .close 1 0x8032
private theorem box12109_13_gram11_checked : box12109_13_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram11_run (by decide +kernel)

def box12109_13_gram5 : Tree 12 := .split 0 0x0 2 3 (47806418155977) box12109_13_gram6 box12109_13_gram11
private theorem box12109_13_gram5_checked : box12109_13_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram5_run box12109_13_gram5_left_eq box12109_13_gram5_right_eq box12109_13_gram6_checked box12109_13_gram11_checked

def box12109_13_gram3 : Tree 12 := .split 0 0x0 2 8 (-186300274118918) box12109_13_gram4 box12109_13_gram5
private theorem box12109_13_gram3_checked : box12109_13_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram3_run box12109_13_gram3_left_eq box12109_13_gram3_right_eq box12109_13_gram4_checked box12109_13_gram5_checked

private def box12109_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_13_gram12_run0 : Option (Grid 12) := box12109_13_gram12_run0Rows.map Grid.ofRows
private theorem box12109_13_gram12_run0_eq : (box12109_13_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_13_gram12_run0 := by decide +kernel

private theorem box12109_13_gram12_run : box12109_13_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_13_gram12_run0 :=
  box12109_13_gram12_run0_eq

private def box12109_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram12_run0 0 0 2 3 (52890138313962) false).map Grid.toRows)
private def box12109_13_gram12_left : Option (Grid 12) := box12109_13_gram12_leftRows.map Grid.ofRows
private theorem box12109_13_gram12_left_eq : splitChild? row12109Orientation.signs box12109_13_gram12_run0 0 0 2 3 (52890138313962) false = box12109_13_gram12_left := by decide +kernel

private def box12109_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram12_run0 0 0 2 3 (52890138313962) true).map Grid.toRows)
private def box12109_13_gram12_right : Option (Grid 12) := box12109_13_gram12_rightRows.map Grid.ofRows
private theorem box12109_13_gram12_right_eq : splitChild? row12109Orientation.signs box12109_13_gram12_run0 0 0 2 3 (52890138313962) true = box12109_13_gram12_right := by decide +kernel

private def box12109_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram12_left.bind (run row12109Orientation.signs 5 0x51a47283a253a1322130))).map Grid.toRows)
private def box12109_13_gram13_run0 : Option (Grid 12) := box12109_13_gram13_run0Rows.map Grid.ofRows
private theorem box12109_13_gram13_run0_eq : (box12109_13_gram12_left.bind (run row12109Orientation.signs 5 0x51a47283a253a1322130)) = box12109_13_gram13_run0 := by decide +kernel

private theorem box12109_13_gram13_run : box12109_13_gram12_left.bind (run row12109Orientation.signs 5 0x51a47283a253a1322130) = box12109_13_gram13_run0 :=
  box12109_13_gram13_run0_eq

private def box12109_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram13_run0 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box12109_13_gram13_left : Option (Grid 12) := box12109_13_gram13_leftRows.map Grid.ofRows
private theorem box12109_13_gram13_left_eq : splitChild? row12109Orientation.signs box12109_13_gram13_run0 0 0 2 8 (-140980850685607) false = box12109_13_gram13_left := by decide +kernel

private def box12109_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram13_run0 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box12109_13_gram13_right : Option (Grid 12) := box12109_13_gram13_rightRows.map Grid.ofRows
private theorem box12109_13_gram13_right_eq : splitChild? row12109Orientation.signs box12109_13_gram13_run0 0 0 2 8 (-140980850685607) true = box12109_13_gram13_right := by decide +kernel

private def box12109_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283))).map Grid.toRows)
private def box12109_13_gram14_run0 : Option (Grid 12) := box12109_13_gram14_run0Rows.map Grid.ofRows
private theorem box12109_13_gram14_run0_eq : (box12109_13_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283)) = box12109_13_gram14_run0 := by decide +kernel

private theorem box12109_13_gram14_run : box12109_13_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283) = box12109_13_gram14_run0 :=
  box12109_13_gram14_run0_eq

private def box12109_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram14_run0 0 0 2 3 (40286215208145) false).map Grid.toRows)
private def box12109_13_gram14_left : Option (Grid 12) := box12109_13_gram14_leftRows.map Grid.ofRows
private theorem box12109_13_gram14_left_eq : splitChild? row12109Orientation.signs box12109_13_gram14_run0 0 0 2 3 (40286215208145) false = box12109_13_gram14_left := by decide +kernel

private def box12109_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram14_run0 0 0 2 3 (40286215208145) true).map Grid.toRows)
private def box12109_13_gram14_right : Option (Grid 12) := box12109_13_gram14_rightRows.map Grid.ofRows
private theorem box12109_13_gram14_right_eq : splitChild? row12109Orientation.signs box12109_13_gram14_run0 0 0 2 3 (40286215208145) true = box12109_13_gram14_right := by decide +kernel

private def box12109_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram14_left.bind (run row12109Orientation.signs 4 0x421051a292712130))).map Grid.toRows)
private def box12109_13_gram15_run0 : Option (Grid 12) := box12109_13_gram15_run0Rows.map Grid.ofRows
private theorem box12109_13_gram15_run0_eq : (box12109_13_gram14_left.bind (run row12109Orientation.signs 4 0x421051a292712130)) = box12109_13_gram15_run0 := by decide +kernel

private theorem box12109_13_gram15_run : box12109_13_gram14_left.bind (run row12109Orientation.signs 4 0x421051a292712130) = box12109_13_gram15_run0 :=
  box12109_13_gram15_run0_eq

private def box12109_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram15_run0 0 0 2 8 (-152310706543935) false).map Grid.toRows)
private def box12109_13_gram15_left : Option (Grid 12) := box12109_13_gram15_leftRows.map Grid.ofRows
private theorem box12109_13_gram15_left_eq : splitChild? row12109Orientation.signs box12109_13_gram15_run0 0 0 2 8 (-152310706543935) false = box12109_13_gram15_left := by decide +kernel

private def box12109_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram15_run0 0 0 2 8 (-152310706543935) true).map Grid.toRows)
private def box12109_13_gram15_right : Option (Grid 12) := box12109_13_gram15_rightRows.map Grid.ofRows
private theorem box12109_13_gram15_right_eq : splitChild? row12109Orientation.signs box12109_13_gram15_run0 0 0 2 8 (-152310706543935) true = box12109_13_gram15_right := by decide +kernel

private def box12109_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram15_left.bind (run row12109Orientation.signs 21 0x6320a9b76582a372b96292719174a25360b2b08263724372917271324271429792b672b6b276b2857283))).map Grid.toRows)
private def box12109_13_gram16_run0 : Option (Grid 12) := box12109_13_gram16_run0Rows.map Grid.ofRows
private theorem box12109_13_gram16_run0_eq : (box12109_13_gram15_left.bind (run row12109Orientation.signs 21 0x6320a9b76582a372b96292719174a25360b2b08263724372917271324271429792b672b6b276b2857283)) = box12109_13_gram16_run0 := by decide +kernel

private theorem box12109_13_gram16_run : box12109_13_gram15_left.bind (run row12109Orientation.signs 21 0x6320a9b76582a372b96292719174a25360b2b08263724372917271324271429792b672b6b276b2857283) = box12109_13_gram16_run0 :=
  box12109_13_gram16_run0_eq

private def box12109_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram16_run0 0 0 2 3 (33984253655236) false).map Grid.toRows)
private def box12109_13_gram16_left : Option (Grid 12) := box12109_13_gram16_leftRows.map Grid.ofRows
private theorem box12109_13_gram16_left_eq : splitChild? row12109Orientation.signs box12109_13_gram16_run0 0 0 2 3 (33984253655236) false = box12109_13_gram16_left := by decide +kernel

private def box12109_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram16_run0 0 0 2 3 (33984253655236) true).map Grid.toRows)
private def box12109_13_gram16_right : Option (Grid 12) := box12109_13_gram16_rightRows.map Grid.ofRows
private theorem box12109_13_gram16_right_eq : splitChild? row12109Orientation.signs box12109_13_gram16_run0 0 0 2 3 (33984253655236) true = box12109_13_gram16_right := by decide +kernel

private def box12109_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram16_left.bind (run row12109Orientation.signs 32 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432b132a13292714271431095b8a9b7b3a7958263826082a3729172b962713292714297b276b1a491747283a253b4a28692a1327132513280329271403121306320))).map Grid.toRows)
private def box12109_13_gram17_run0 : Option (Grid 12) := box12109_13_gram17_run0Rows.map Grid.ofRows
private theorem box12109_13_gram17_run0_eq : (box12109_13_gram16_left.bind (run row12109Orientation.signs 32 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432b132a13292714271431095b8a9b7b3a7958263826082a3729172b962713292714297b276b1a491747283a253b4a28692a1327132513280329271403121306320)) = box12109_13_gram17_run0 := by decide +kernel

private def box12109_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram17_run0.bind (run row12109Orientation.signs 27 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432))).map Grid.toRows)
private def box12109_13_gram17_run32 : Option (Grid 12) := box12109_13_gram17_run32Rows.map Grid.ofRows
private theorem box12109_13_gram17_run32_eq : (box12109_13_gram17_run0.bind (run row12109Orientation.signs 27 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432)) = box12109_13_gram17_run32 := by decide +kernel

private theorem box12109_13_gram17_run : box12109_13_gram16_left.bind (run row12109Orientation.signs 59 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432b132a13292714271431095b8a9b7b3a7958263826082a3729172b962713292714297b276b1a491747283a253b4a28692a1327132513280329271403121306320) = box12109_13_gram17_run32 :=
  run_from_eq row12109Orientation.signs 32 27 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432b132a13292714271431095b8a9b7b3a7958263826082a3729172b962713292714297b276b1a491747283a253b4a28692a1327132513280329271403121306320 box12109_13_gram17_run0_eq (box12109_13_gram17_run32_eq)

def box12109_13_gram17 : Tree 12 := .close 59 0xb19691a46194647291726172b962713297b176b172b1b971b2719271612076baa9b7b1972197b195b1a491a4a1946194b962a6326432b132a13292714271431095b8a9b7b3a7958263826082a3729172b962713292714297b276b1a491747283a253b4a28692a1327132513280329271403121306320
private theorem box12109_13_gram17_checked : box12109_13_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram17_run (by decide +kernel)

private def box12109_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram16_right.bind (run row12109Orientation.signs 16 0x21b6b1a4a19461949174b4a29172615274326432a13271325132423143212130))).map Grid.toRows)
private def box12109_13_gram18_run0 : Option (Grid 12) := box12109_13_gram18_run0Rows.map Grid.ofRows
private theorem box12109_13_gram18_run0_eq : (box12109_13_gram16_right.bind (run row12109Orientation.signs 16 0x21b6b1a4a19461949174b4a29172615274326432a13271325132423143212130)) = box12109_13_gram18_run0 := by decide +kernel

private theorem box12109_13_gram18_run : box12109_13_gram16_right.bind (run row12109Orientation.signs 16 0x21b6b1a4a19461949174b4a29172615274326432a13271325132423143212130) = box12109_13_gram18_run0 :=
  box12109_13_gram18_run0_eq

def box12109_13_gram18 : Tree 12 := .close 16 0x21b6b1a4a19461949174b4a29172615274326432a13271325132423143212130
private theorem box12109_13_gram18_checked : box12109_13_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram18_run (by decide +kernel)

def box12109_13_gram16 : Tree 12 := .split 21 0x6320a9b76582a372b96292719174a25360b2b08263724372917271324271429792b672b6b276b2857283 2 3 (33984253655236) box12109_13_gram17 box12109_13_gram18
private theorem box12109_13_gram16_checked : box12109_13_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram16_run box12109_13_gram16_left_eq box12109_13_gram16_right_eq box12109_13_gram17_checked box12109_13_gram18_checked

private def box12109_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram15_right.bind (run row12109Orientation.signs 15 0xa372a25386926582a3729271a253b372437271324271429792b6b2857283))).map Grid.toRows)
private def box12109_13_gram19_run0 : Option (Grid 12) := box12109_13_gram19_run0Rows.map Grid.ofRows
private theorem box12109_13_gram19_run0_eq : (box12109_13_gram15_right.bind (run row12109Orientation.signs 15 0xa372a25386926582a3729271a253b372437271324271429792b6b2857283)) = box12109_13_gram19_run0 := by decide +kernel

private theorem box12109_13_gram19_run : box12109_13_gram15_right.bind (run row12109Orientation.signs 15 0xa372a25386926582a3729271a253b372437271324271429792b6b2857283) = box12109_13_gram19_run0 :=
  box12109_13_gram19_run0_eq

private def box12109_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram19_run0 0 0 2 3 (33984253655236) false).map Grid.toRows)
private def box12109_13_gram19_left : Option (Grid 12) := box12109_13_gram19_leftRows.map Grid.ofRows
private theorem box12109_13_gram19_left_eq : splitChild? row12109Orientation.signs box12109_13_gram19_run0 0 0 2 3 (33984253655236) false = box12109_13_gram19_left := by decide +kernel

private def box12109_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram19_run0 0 0 2 3 (33984253655236) true).map Grid.toRows)
private def box12109_13_gram19_right : Option (Grid 12) := box12109_13_gram19_rightRows.map Grid.ofRows
private theorem box12109_13_gram19_right_eq : splitChild? row12109Orientation.signs box12109_13_gram19_run0 0 0 2 3 (33984253655236) true = box12109_13_gram19_right := by decide +kernel

private def box12109_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram19_left.bind (run row12109Orientation.signs 16 0x72b6762161949174648291727132427184a07283a8327132a032803240312130))).map Grid.toRows)
private def box12109_13_gram20_run0 : Option (Grid 12) := box12109_13_gram20_run0Rows.map Grid.ofRows
private theorem box12109_13_gram20_run0_eq : (box12109_13_gram19_left.bind (run row12109Orientation.signs 16 0x72b6762161949174648291727132427184a07283a8327132a032803240312130)) = box12109_13_gram20_run0 := by decide +kernel

private theorem box12109_13_gram20_run : box12109_13_gram19_left.bind (run row12109Orientation.signs 16 0x72b6762161949174648291727132427184a07283a8327132a032803240312130) = box12109_13_gram20_run0 :=
  box12109_13_gram20_run0_eq

def box12109_13_gram20 : Tree 12 := .close 16 0x72b6762161949174648291727132427184a07283a8327132a032803240312130
private theorem box12109_13_gram20_checked : box12109_13_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram20_run (by decide +kernel)

private def box12109_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram19_right.bind (run row12109Orientation.signs 17 0xb162b132b26121b6b1a461949174b4a26482917284526152a1327132513242312130))).map Grid.toRows)
private def box12109_13_gram21_run0 : Option (Grid 12) := box12109_13_gram21_run0Rows.map Grid.ofRows
private theorem box12109_13_gram21_run0_eq : (box12109_13_gram19_right.bind (run row12109Orientation.signs 17 0xb162b132b26121b6b1a461949174b4a26482917284526152a1327132513242312130)) = box12109_13_gram21_run0 := by decide +kernel

private theorem box12109_13_gram21_run : box12109_13_gram19_right.bind (run row12109Orientation.signs 17 0xb162b132b26121b6b1a461949174b4a26482917284526152a1327132513242312130) = box12109_13_gram21_run0 :=
  box12109_13_gram21_run0_eq

def box12109_13_gram21 : Tree 12 := .close 17 0xb162b132b26121b6b1a461949174b4a26482917284526152a1327132513242312130
private theorem box12109_13_gram21_checked : box12109_13_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram21_run (by decide +kernel)

def box12109_13_gram19 : Tree 12 := .split 15 0xa372a25386926582a3729271a253b372437271324271429792b6b2857283 2 3 (33984253655236) box12109_13_gram20 box12109_13_gram21
private theorem box12109_13_gram19_checked : box12109_13_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram19_run box12109_13_gram19_left_eq box12109_13_gram19_right_eq box12109_13_gram20_checked box12109_13_gram21_checked

def box12109_13_gram15 : Tree 12 := .split 4 0x421051a292712130 2 8 (-152310706543935) box12109_13_gram16 box12109_13_gram19
private theorem box12109_13_gram15_checked : box12109_13_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram15_run box12109_13_gram15_left_eq box12109_13_gram15_right_eq box12109_13_gram16_checked box12109_13_gram19_checked

private def box12109_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram14_right.bind (run row12109Orientation.signs 28 0x21b7b19772b6b296b195b1a49174b4a29172b962a132713292714271762195b84297b29661949174728395829172b9627132513292712130))).map Grid.toRows)
private def box12109_13_gram22_run0 : Option (Grid 12) := box12109_13_gram22_run0Rows.map Grid.ofRows
private theorem box12109_13_gram22_run0_eq : (box12109_13_gram14_right.bind (run row12109Orientation.signs 28 0x21b7b19772b6b296b195b1a49174b4a29172b962a132713292714271762195b84297b29661949174728395829172b9627132513292712130)) = box12109_13_gram22_run0 := by decide +kernel

private theorem box12109_13_gram22_run : box12109_13_gram14_right.bind (run row12109Orientation.signs 28 0x21b7b19772b6b296b195b1a49174b4a29172b962a132713292714271762195b84297b29661949174728395829172b9627132513292712130) = box12109_13_gram22_run0 :=
  box12109_13_gram22_run0_eq

def box12109_13_gram22 : Tree 12 := .close 28 0x21b7b19772b6b296b195b1a49174b4a29172b962a132713292714271762195b84297b29661949174728395829172b9627132513292712130
private theorem box12109_13_gram22_checked : box12109_13_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram22_run (by decide +kernel)

def box12109_13_gram14 : Tree 12 := .split 4 0x92b672b6b2857283 2 3 (40286215208145) box12109_13_gram15 box12109_13_gram22
private theorem box12109_13_gram14_checked : box12109_13_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram14_run box12109_13_gram14_left_eq box12109_13_gram14_right_eq box12109_13_gram15_checked box12109_13_gram22_checked

private theorem box12109_13_gram23_run : box12109_13_gram13_right.bind (run row12109Orientation.signs 0 0x0) = box12109_13_gram13_right :=
  run_from_zero row12109Orientation.signs 0 box12109_13_gram13_right

private def box12109_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram13_right 0 0 2 3 (40286215208145) false).map Grid.toRows)
private def box12109_13_gram23_left : Option (Grid 12) := box12109_13_gram23_leftRows.map Grid.ofRows
private theorem box12109_13_gram23_left_eq : splitChild? row12109Orientation.signs box12109_13_gram13_right 0 0 2 3 (40286215208145) false = box12109_13_gram23_left := by decide +kernel

private def box12109_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram13_right 0 0 2 3 (40286215208145) true).map Grid.toRows)
private def box12109_13_gram23_right : Option (Grid 12) := box12109_13_gram23_rightRows.map Grid.ofRows
private theorem box12109_13_gram23_right_eq : splitChild? row12109Orientation.signs box12109_13_gram13_right 0 0 2 3 (40286215208145) true = box12109_13_gram23_right := by decide +kernel

private def box12109_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram23_left.bind (run row12109Orientation.signs 32 0xb8a7a387a285a8324031a8404310a3874031a8404310a04140314310a832a13240314310a387a285a03240314372a832427142a74297a387a285728351a2a832a13292712130))).map Grid.toRows)
private def box12109_13_gram24_run0 : Option (Grid 12) := box12109_13_gram24_run0Rows.map Grid.ofRows
private theorem box12109_13_gram24_run0_eq : (box12109_13_gram23_left.bind (run row12109Orientation.signs 32 0xb8a7a387a285a8324031a8404310a3874031a8404310a04140314310a832a13240314310a387a285a03240314372a832427142a74297a387a285728351a2a832a13292712130)) = box12109_13_gram24_run0 := by decide +kernel

private def box12109_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram24_run0.bind (run row12109Orientation.signs 3 0xb8a7a387a285))).map Grid.toRows)
private def box12109_13_gram24_run32 : Option (Grid 12) := box12109_13_gram24_run32Rows.map Grid.ofRows
private theorem box12109_13_gram24_run32_eq : (box12109_13_gram24_run0.bind (run row12109Orientation.signs 3 0xb8a7a387a285)) = box12109_13_gram24_run32 := by decide +kernel

private theorem box12109_13_gram24_run : box12109_13_gram23_left.bind (run row12109Orientation.signs 35 0xb8a7a387a285a8324031a8404310a3874031a8404310a04140314310a832a13240314310a387a285a03240314372a832427142a74297a387a285728351a2a832a13292712130) = box12109_13_gram24_run32 :=
  run_from_eq row12109Orientation.signs 32 3 0xb8a7a387a285a8324031a8404310a3874031a8404310a04140314310a832a13240314310a387a285a03240314372a832427142a74297a387a285728351a2a832a13292712130 box12109_13_gram24_run0_eq (box12109_13_gram24_run32_eq)

private def box12109_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram24_run32 0 0 2 8 (-129650994827279) false).map Grid.toRows)
private def box12109_13_gram24_left : Option (Grid 12) := box12109_13_gram24_leftRows.map Grid.ofRows
private theorem box12109_13_gram24_left_eq : splitChild? row12109Orientation.signs box12109_13_gram24_run32 0 0 2 8 (-129650994827279) false = box12109_13_gram24_left := by decide +kernel

private def box12109_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram24_run32 0 0 2 8 (-129650994827279) true).map Grid.toRows)
private def box12109_13_gram24_right : Option (Grid 12) := box12109_13_gram24_rightRows.map Grid.ofRows
private theorem box12109_13_gram24_right_eq : splitChild? row12109Orientation.signs box12109_13_gram24_run32 0 0 2 8 (-129650994827279) true = box12109_13_gram24_right := by decide +kernel

private def box12109_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram24_left.bind (run row12109Orientation.signs 32 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271403184a04310b8a76497a38792b6b285a28576b2b4a274a24372a8526152a83271325132427140314310b8a742a7a387b285a28572836582a852a83240314310))).map Grid.toRows)
private def box12109_13_gram25_run0 : Option (Grid 12) := box12109_13_gram25_run0Rows.map Grid.ofRows
private theorem box12109_13_gram25_run0_eq : (box12109_13_gram24_left.bind (run row12109Orientation.signs 32 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271403184a04310b8a76497a38792b6b285a28576b2b4a274a24372a8526152a83271325132427140314310b8a742a7a387b285a28572836582a852a83240314310)) = box12109_13_gram25_run0 := by decide +kernel

private def box12109_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram25_run0.bind (run row12109Orientation.signs 32 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271))).map Grid.toRows)
private def box12109_13_gram25_run32 : Option (Grid 12) := box12109_13_gram25_run32Rows.map Grid.ofRows
private theorem box12109_13_gram25_run32_eq : (box12109_13_gram25_run0.bind (run row12109Orientation.signs 32 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271)) = box12109_13_gram25_run32 := by decide +kernel

private def box12109_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram25_run32.bind (run row12109Orientation.signs 12 0xb36263426432429663949384847342736472637243728432))).map Grid.toRows)
private def box12109_13_gram25_run64 : Option (Grid 12) := box12109_13_gram25_run64Rows.map Grid.ofRows
private theorem box12109_13_gram25_run64_eq : (box12109_13_gram25_run32.bind (run row12109Orientation.signs 12 0xb36263426432429663949384847342736472637243728432)) = box12109_13_gram25_run64 := by decide +kernel

private theorem box12109_13_gram25_run : box12109_13_gram24_left.bind (run row12109Orientation.signs 76 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271403184a04310b8a76497a38792b6b285a28576b2b4a274a24372a8526152a83271325132427140314310b8a742a7a387b285a28572836582a852a83240314310) = box12109_13_gram25_run64 :=
  run_from_eq row12109Orientation.signs 32 44 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271403184a04310b8a76497a38792b6b285a28576b2b4a274a24372a8526152a83271325132427140314310b8a742a7a387b285a28572836582a852a83240314310 box12109_13_gram25_run0_eq (run_from_eq row12109Orientation.signs 32 12 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271 box12109_13_gram25_run32_eq (box12109_13_gram25_run64_eq))

def box12109_13_gram25 : Tree 12 := .close 76 0xb3626342643242966394938484734273647263724372843276b143104296b1a4619491744273724376b26482617284327432b132a13240314310b4a7a38792b64296b285a285b1a474a26472b3729372a852a83292714271403184a04310b8a76497a38792b6b285a28576b2b4a274a24372a8526152a83271325132427140314310b8a742a7a387b285a28572836582a852a83240314310
private theorem box12109_13_gram25_checked : box12109_13_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram25_run (by decide +kernel)

private def box12109_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram24_right.bind (run row12109Orientation.signs 20 0x7243431042b6b296b285b9a4648284324031b4a79274b4838473427374a2b3724372427142a77283))).map Grid.toRows)
private def box12109_13_gram26_run0 : Option (Grid 12) := box12109_13_gram26_run0Rows.map Grid.ofRows
private theorem box12109_13_gram26_run0_eq : (box12109_13_gram24_right.bind (run row12109Orientation.signs 20 0x7243431042b6b296b285b9a4648284324031b4a79274b4838473427374a2b3724372427142a77283)) = box12109_13_gram26_run0 := by decide +kernel

private theorem box12109_13_gram26_run : box12109_13_gram24_right.bind (run row12109Orientation.signs 20 0x7243431042b6b296b285b9a4648284324031b4a79274b4838473427374a2b3724372427142a77283) = box12109_13_gram26_run0 :=
  box12109_13_gram26_run0_eq

def box12109_13_gram26 : Tree 12 := .close 20 0x7243431042b6b296b285b9a4648284324031b4a79274b4838473427374a2b3724372427142a77283
private theorem box12109_13_gram26_checked : box12109_13_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram26_run (by decide +kernel)

def box12109_13_gram24 : Tree 12 := .split 35 0xb8a7a387a285a8324031a8404310a3874031a8404310a04140314310a832a13240314310a387a285a03240314372a832427142a74297a387a285728351a2a832a13292712130 2 8 (-129650994827279) box12109_13_gram25 box12109_13_gram26
private theorem box12109_13_gram24_checked : box12109_13_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram24_run box12109_13_gram24_left_eq box12109_13_gram24_right_eq box12109_13_gram25_checked box12109_13_gram26_checked

private def box12109_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram23_right.bind (run row12109Orientation.signs 32 0xb972b96272b1b2719271b261724172b6b2964296b1a46194a17474a26482b96284526452615242717621b4a761949174b4a274a286926582917271329271427142a74297728386926152a132513292712130))).map Grid.toRows)
private def box12109_13_gram27_run0 : Option (Grid 12) := box12109_13_gram27_run0Rows.map Grid.ofRows
private theorem box12109_13_gram27_run0_eq : (box12109_13_gram23_right.bind (run row12109Orientation.signs 32 0xb972b96272b1b2719271b261724172b6b2964296b1a46194a17474a26482b96284526452615242717621b4a761949174b4a274a286926582917271329271427142a74297728386926152a132513292712130)) = box12109_13_gram27_run0 := by decide +kernel

private def box12109_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram27_run0.bind (run row12109Orientation.signs 9 0xb972b96272b1b2719271b261724172b6b296))).map Grid.toRows)
private def box12109_13_gram27_run32 : Option (Grid 12) := box12109_13_gram27_run32Rows.map Grid.ofRows
private theorem box12109_13_gram27_run32_eq : (box12109_13_gram27_run0.bind (run row12109Orientation.signs 9 0xb972b96272b1b2719271b261724172b6b296)) = box12109_13_gram27_run32 := by decide +kernel

private theorem box12109_13_gram27_run : box12109_13_gram23_right.bind (run row12109Orientation.signs 41 0xb972b96272b1b2719271b261724172b6b2964296b1a46194a17474a26482b96284526452615242717621b4a761949174b4a274a286926582917271329271427142a74297728386926152a132513292712130) = box12109_13_gram27_run32 :=
  run_from_eq row12109Orientation.signs 32 9 0xb972b96272b1b2719271b261724172b6b2964296b1a46194a17474a26482b96284526452615242717621b4a761949174b4a274a286926582917271329271427142a74297728386926152a132513292712130 box12109_13_gram27_run0_eq (box12109_13_gram27_run32_eq)

def box12109_13_gram27 : Tree 12 := .close 41 0xb972b96272b1b2719271b261724172b6b2964296b1a46194a17474a26482b96284526452615242717621b4a761949174b4a274a286926582917271329271427142a74297728386926152a132513292712130
private theorem box12109_13_gram27_checked : box12109_13_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram27_run (by decide +kernel)

def box12109_13_gram23 : Tree 12 := .split 0 0x0 2 3 (40286215208145) box12109_13_gram24 box12109_13_gram27
private theorem box12109_13_gram23_checked : box12109_13_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram23_run box12109_13_gram23_left_eq box12109_13_gram23_right_eq box12109_13_gram24_checked box12109_13_gram27_checked

def box12109_13_gram13 : Tree 12 := .split 5 0x51a47283a253a1322130 2 8 (-140980850685607) box12109_13_gram14 box12109_13_gram23
private theorem box12109_13_gram13_checked : box12109_13_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram13_run box12109_13_gram13_left_eq box12109_13_gram13_right_eq box12109_13_gram14_checked box12109_13_gram23_checked

private def box12109_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram12_right.bind (run row12109Orientation.signs 11 0x43a29271427142979172927151a472834253a1322130))).map Grid.toRows)
private def box12109_13_gram28_run0 : Option (Grid 12) := box12109_13_gram28_run0Rows.map Grid.ofRows
private theorem box12109_13_gram28_run0_eq : (box12109_13_gram12_right.bind (run row12109Orientation.signs 11 0x43a29271427142979172927151a472834253a1322130)) = box12109_13_gram28_run0 := by decide +kernel

private theorem box12109_13_gram28_run : box12109_13_gram12_right.bind (run row12109Orientation.signs 11 0x43a29271427142979172927151a472834253a1322130) = box12109_13_gram28_run0 :=
  box12109_13_gram28_run0_eq

private def box12109_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram28_run0 0 0 2 8 (-140980850685607) false).map Grid.toRows)
private def box12109_13_gram28_left : Option (Grid 12) := box12109_13_gram28_leftRows.map Grid.ofRows
private theorem box12109_13_gram28_left_eq : splitChild? row12109Orientation.signs box12109_13_gram28_run0 0 0 2 8 (-140980850685607) false = box12109_13_gram28_left := by decide +kernel

private def box12109_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram28_run0 0 0 2 8 (-140980850685607) true).map Grid.toRows)
private def box12109_13_gram28_right : Option (Grid 12) := box12109_13_gram28_rightRows.map Grid.ofRows
private theorem box12109_13_gram28_right_eq : splitChild? row12109Orientation.signs box12109_13_gram28_run0 0 0 2 8 (-140980850685607) true = box12109_13_gram28_right := by decide +kernel

private def box12109_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram28_left.bind (run row12109Orientation.signs 31 0xa194a174748384924372a1727142713292714271432174bab4a9a9b7429784537243b4a2a9729172b962927142714321429792b672b6b276b285a2857283))).map Grid.toRows)
private def box12109_13_gram29_run0 : Option (Grid 12) := box12109_13_gram29_run0Rows.map Grid.ofRows
private theorem box12109_13_gram29_run0_eq : (box12109_13_gram28_left.bind (run row12109Orientation.signs 31 0xa194a174748384924372a1727142713292714271432174bab4a9a9b7429784537243b4a2a9729172b962927142714321429792b672b6b276b285a2857283)) = box12109_13_gram29_run0 := by decide +kernel

private theorem box12109_13_gram29_run : box12109_13_gram28_left.bind (run row12109Orientation.signs 31 0xa194a174748384924372a1727142713292714271432174bab4a9a9b7429784537243b4a2a9729172b962927142714321429792b672b6b276b285a2857283) = box12109_13_gram29_run0 :=
  box12109_13_gram29_run0_eq

def box12109_13_gram29 : Tree 12 := .close 31 0xa194a174748384924372a1727142713292714271432174bab4a9a9b7429784537243b4a2a9729172b962927142714321429792b672b6b276b285a2857283
private theorem box12109_13_gram29_checked : box12109_13_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram29_run (by decide +kernel)

private def box12109_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram28_right.bind (run row12109Orientation.signs 2 0x65828692))).map Grid.toRows)
private def box12109_13_gram30_run0 : Option (Grid 12) := box12109_13_gram30_run0Rows.map Grid.ofRows
private theorem box12109_13_gram30_run0_eq : (box12109_13_gram28_right.bind (run row12109Orientation.signs 2 0x65828692)) = box12109_13_gram30_run0 := by decide +kernel

private theorem box12109_13_gram30_run : box12109_13_gram28_right.bind (run row12109Orientation.signs 2 0x65828692) = box12109_13_gram30_run0 :=
  box12109_13_gram30_run0_eq

private def box12109_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram30_run0 0 0 2 3 (65494061419779) false).map Grid.toRows)
private def box12109_13_gram30_left : Option (Grid 12) := box12109_13_gram30_leftRows.map Grid.ofRows
private theorem box12109_13_gram30_left_eq : splitChild? row12109Orientation.signs box12109_13_gram30_run0 0 0 2 3 (65494061419779) false = box12109_13_gram30_left := by decide +kernel

private def box12109_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram30_run0 0 0 2 3 (65494061419779) true).map Grid.toRows)
private def box12109_13_gram30_right : Option (Grid 12) := box12109_13_gram30_rightRows.map Grid.ofRows
private theorem box12109_13_gram30_right_eq : splitChild? row12109Orientation.signs box12109_13_gram30_run0 0 0 2 3 (65494061419779) true = box12109_13_gram30_right := by decide +kernel

private def box12109_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram30_left.bind (run row12109Orientation.signs 29 0x21737142427142a772b6762172b6619464524271762172b661946452762161946582645286926582927186929172927142717283917261522130))).map Grid.toRows)
private def box12109_13_gram31_run0 : Option (Grid 12) := box12109_13_gram31_run0Rows.map Grid.ofRows
private theorem box12109_13_gram31_run0_eq : (box12109_13_gram30_left.bind (run row12109Orientation.signs 29 0x21737142427142a772b6762172b6619464524271762172b661946452762161946582645286926582927186929172927142717283917261522130)) = box12109_13_gram31_run0 := by decide +kernel

private theorem box12109_13_gram31_run : box12109_13_gram30_left.bind (run row12109Orientation.signs 29 0x21737142427142a772b6762172b6619464524271762172b661946452762161946582645286926582927186929172927142717283917261522130) = box12109_13_gram31_run0 :=
  box12109_13_gram31_run0_eq

def box12109_13_gram31 : Tree 12 := .close 29 0x21737142427142a772b6762172b6619464524271762172b661946452762161946582645286926582927186929172927142717283917261522130
private theorem box12109_13_gram31_checked : box12109_13_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram31_run (by decide +kernel)

private def box12109_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram30_right.bind (run row12109Orientation.signs 31 0x6194917461b264826182b172917281727132427142a772b6b296b1a4b4a2b1a28692b962a13292717621b29661947283a253917264526152513242712130))).map Grid.toRows)
private def box12109_13_gram32_run0 : Option (Grid 12) := box12109_13_gram32_run0Rows.map Grid.ofRows
private theorem box12109_13_gram32_run0_eq : (box12109_13_gram30_right.bind (run row12109Orientation.signs 31 0x6194917461b264826182b172917281727132427142a772b6b296b1a4b4a2b1a28692b962a13292717621b29661947283a253917264526152513242712130)) = box12109_13_gram32_run0 := by decide +kernel

private theorem box12109_13_gram32_run : box12109_13_gram30_right.bind (run row12109Orientation.signs 31 0x6194917461b264826182b172917281727132427142a772b6b296b1a4b4a2b1a28692b962a13292717621b29661947283a253917264526152513242712130) = box12109_13_gram32_run0 :=
  box12109_13_gram32_run0_eq

def box12109_13_gram32 : Tree 12 := .close 31 0x6194917461b264826182b172917281727132427142a772b6b296b1a4b4a2b1a28692b962a13292717621b29661947283a253917264526152513242712130
private theorem box12109_13_gram32_checked : box12109_13_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram32_run (by decide +kernel)

def box12109_13_gram30 : Tree 12 := .split 2 0x65828692 2 3 (65494061419779) box12109_13_gram31 box12109_13_gram32
private theorem box12109_13_gram30_checked : box12109_13_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram30_run box12109_13_gram30_left_eq box12109_13_gram30_right_eq box12109_13_gram31_checked box12109_13_gram32_checked

def box12109_13_gram28 : Tree 12 := .split 11 0x43a29271427142979172927151a472834253a1322130 2 8 (-140980850685607) box12109_13_gram29 box12109_13_gram30
private theorem box12109_13_gram28_checked : box12109_13_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram28_run box12109_13_gram28_left_eq box12109_13_gram28_right_eq box12109_13_gram29_checked box12109_13_gram30_checked

def box12109_13_gram12 : Tree 12 := .split 3 0x92b672b6b285 2 3 (52890138313962) box12109_13_gram13 box12109_13_gram28
private theorem box12109_13_gram12_checked : box12109_13_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram12_run box12109_13_gram12_left_eq box12109_13_gram12_right_eq box12109_13_gram13_checked box12109_13_gram28_checked

def box12109_13_gram2 : Tree 12 := .split 0 0x0 2 8 (-163640562402262) box12109_13_gram3 box12109_13_gram12
private theorem box12109_13_gram2_checked : box12109_13_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram2_run box12109_13_gram2_left_eq box12109_13_gram2_right_eq box12109_13_gram3_checked box12109_13_gram12_checked

private def box12109_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram1_right.bind (run row12109Orientation.signs 32 0x72b672837621728561947521612064b9b4a29172b96251425132927142718231213032104297b29672839172b962813292712130321072b6b2857283425382312130))).map Grid.toRows)
private def box12109_13_gram33_run0 : Option (Grid 12) := box12109_13_gram33_run0Rows.map Grid.ofRows
private theorem box12109_13_gram33_run0_eq : (box12109_13_gram1_right.bind (run row12109Orientation.signs 32 0x72b672837621728561947521612064b9b4a29172b96251425132927142718231213032104297b29672839172b962813292712130321072b6b2857283425382312130)) = box12109_13_gram33_run0 := by decide +kernel

private def box12109_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram33_run0.bind (run row12109Orientation.signs 1 0x72b6))).map Grid.toRows)
private def box12109_13_gram33_run32 : Option (Grid 12) := box12109_13_gram33_run32Rows.map Grid.ofRows
private theorem box12109_13_gram33_run32_eq : (box12109_13_gram33_run0.bind (run row12109Orientation.signs 1 0x72b6)) = box12109_13_gram33_run32 := by decide +kernel

private theorem box12109_13_gram33_run : box12109_13_gram1_right.bind (run row12109Orientation.signs 33 0x72b672837621728561947521612064b9b4a29172b96251425132927142718231213032104297b29672839172b962813292712130321072b6b2857283425382312130) = box12109_13_gram33_run32 :=
  run_from_eq row12109Orientation.signs 32 1 0x72b672837621728561947521612064b9b4a29172b96251425132927142718231213032104297b29672839172b962813292712130321072b6b2857283425382312130 box12109_13_gram33_run0_eq (box12109_13_gram33_run32_eq)

def box12109_13_gram33 : Tree 12 := .close 33 0x72b672837621728561947521612064b9b4a29172b96251425132927142718231213032104297b29672839172b962813292712130321072b6b2857283425382312130
private theorem box12109_13_gram33_checked : box12109_13_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram33_run (by decide +kernel)

def box12109_13_gram1 : Tree 12 := .split 2 0xa2853280 2 3 (78097984525596) box12109_13_gram2 box12109_13_gram33
theorem box12109_13_gram1_checked : box12109_13_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram1_run box12109_13_gram1_left_eq box12109_13_gram1_right_eq box12109_13_gram2_checked box12109_13_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
