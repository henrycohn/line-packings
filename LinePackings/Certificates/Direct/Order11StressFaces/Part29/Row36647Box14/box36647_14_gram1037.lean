module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram925_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_14_gram1037_run0 : Option (Grid 11) := box36647_14_gram1037_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1037_run0_eq : (box36647_14_gram925_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_14_gram1037_run0 := by decide +kernel

private theorem box36647_14_gram1037_run : box36647_14_gram925_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_14_gram1037_run0 :=
  box36647_14_gram1037_run0_eq

private def box36647_14_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1037_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram1037_left : Option (Grid 11) := box36647_14_gram1037_leftRows.map Grid.ofRows
private theorem box36647_14_gram1037_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1037_run0 0 0 5 6 (52726045636846) false = box36647_14_gram1037_left := by decide +kernel

private def box36647_14_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1037_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram1037_right : Option (Grid 11) := box36647_14_gram1037_rightRows.map Grid.ofRows
private theorem box36647_14_gram1037_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1037_run0 0 0 5 6 (52726045636846) true = box36647_14_gram1037_right := by decide +kernel

private def box36647_14_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1037_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265))).map Grid.toRows)
private def box36647_14_gram1038_run0 : Option (Grid 11) := box36647_14_gram1038_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1038_run0_eq : (box36647_14_gram1037_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265)) = box36647_14_gram1038_run0 := by decide +kernel

private theorem box36647_14_gram1038_run : box36647_14_gram1037_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265) = box36647_14_gram1038_run0 :=
  box36647_14_gram1038_run0_eq

private def box36647_14_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1038_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1038_left : Option (Grid 11) := box36647_14_gram1038_leftRows.map Grid.ofRows
private theorem box36647_14_gram1038_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1038_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1038_left := by decide +kernel

private def box36647_14_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1038_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1038_right : Option (Grid 11) := box36647_14_gram1038_rightRows.map Grid.ofRows
private theorem box36647_14_gram1038_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1038_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1038_right := by decide +kernel

private def box36647_14_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1038_left.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_14_gram1039_run0 : Option (Grid 11) := box36647_14_gram1039_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1039_run0_eq : (box36647_14_gram1038_left.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_14_gram1039_run0 := by decide +kernel

private theorem box36647_14_gram1039_run : box36647_14_gram1038_left.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_14_gram1039_run0 :=
  box36647_14_gram1039_run0_eq

def box36647_14_gram1039 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_14_gram1039_checked : box36647_14_gram1039.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1038_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1039_run (by decide +kernel)

private def box36647_14_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1038_right.bind (run row36647Orientation.signs 5 0x615465a2645161949154))).map Grid.toRows)
private def box36647_14_gram1040_run0 : Option (Grid 11) := box36647_14_gram1040_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1040_run0_eq : (box36647_14_gram1038_right.bind (run row36647Orientation.signs 5 0x615465a2645161949154)) = box36647_14_gram1040_run0 := by decide +kernel

private theorem box36647_14_gram1040_run : box36647_14_gram1038_right.bind (run row36647Orientation.signs 5 0x615465a2645161949154) = box36647_14_gram1040_run0 :=
  box36647_14_gram1040_run0_eq

def box36647_14_gram1040 : Tree 11 := .close 5 0x615465a2645161949154
private theorem box36647_14_gram1040_checked : box36647_14_gram1040.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1038_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1040_run (by decide +kernel)

def box36647_14_gram1038 : Tree 11 := .split 4 0xa26565a261a5a265 4 5 (126695877778564) box36647_14_gram1039 box36647_14_gram1040
private theorem box36647_14_gram1038_checked : box36647_14_gram1038.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1037_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1038_run box36647_14_gram1038_left_eq box36647_14_gram1038_right_eq box36647_14_gram1039_checked box36647_14_gram1040_checked

private def box36647_14_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1037_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1041_run0 : Option (Grid 11) := box36647_14_gram1041_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1041_run0_eq : (box36647_14_gram1037_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1041_run0 := by decide +kernel

private theorem box36647_14_gram1041_run : box36647_14_gram1037_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1041_run0 :=
  box36647_14_gram1041_run0_eq

private def box36647_14_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1041_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1041_left : Option (Grid 11) := box36647_14_gram1041_leftRows.map Grid.ofRows
private theorem box36647_14_gram1041_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1041_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1041_left := by decide +kernel

private def box36647_14_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1041_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1041_right : Option (Grid 11) := box36647_14_gram1041_rightRows.map Grid.ofRows
private theorem box36647_14_gram1041_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1041_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1041_right := by decide +kernel

private def box36647_14_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1041_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_14_gram1042_run0 : Option (Grid 11) := box36647_14_gram1042_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1042_run0_eq : (box36647_14_gram1041_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram1042_run0 := by decide +kernel

private theorem box36647_14_gram1042_run : box36647_14_gram1041_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram1042_run0 :=
  box36647_14_gram1042_run0_eq

private def box36647_14_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1042_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1042_left : Option (Grid 11) := box36647_14_gram1042_leftRows.map Grid.ofRows
private theorem box36647_14_gram1042_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1042_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram1042_left := by decide +kernel

private def box36647_14_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1042_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1042_right : Option (Grid 11) := box36647_14_gram1042_rightRows.map Grid.ofRows
private theorem box36647_14_gram1042_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1042_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram1042_right := by decide +kernel

private def box36647_14_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1042_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_14_gram1043_run0 : Option (Grid 11) := box36647_14_gram1043_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1043_run0_eq : (box36647_14_gram1042_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_14_gram1043_run0 := by decide +kernel

private theorem box36647_14_gram1043_run : box36647_14_gram1042_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_14_gram1043_run0 :=
  box36647_14_gram1043_run0_eq

private def box36647_14_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1043_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1043_left : Option (Grid 11) := box36647_14_gram1043_leftRows.map Grid.ofRows
private theorem box36647_14_gram1043_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1043_run0 0 0 5 6 (77382656350752) false = box36647_14_gram1043_left := by decide +kernel

private def box36647_14_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1043_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1043_right : Option (Grid 11) := box36647_14_gram1043_rightRows.map Grid.ofRows
private theorem box36647_14_gram1043_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1043_run0 0 0 5 6 (77382656350752) true = box36647_14_gram1043_right := by decide +kernel

private def box36647_14_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1043_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_14_gram1044_run0 : Option (Grid 11) := box36647_14_gram1044_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1044_run0_eq : (box36647_14_gram1043_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_14_gram1044_run0 := by decide +kernel

private theorem box36647_14_gram1044_run : box36647_14_gram1043_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_14_gram1044_run0 :=
  box36647_14_gram1044_run0_eq

def box36647_14_gram1044 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_14_gram1044_checked : box36647_14_gram1044.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1043_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1044_run (by decide +kernel)

private def box36647_14_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1043_right.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154615221a6a465a2659564))).map Grid.toRows)
private def box36647_14_gram1045_run0 : Option (Grid 11) := box36647_14_gram1045_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1045_run0_eq : (box36647_14_gram1043_right.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154615221a6a465a2659564)) = box36647_14_gram1045_run0 := by decide +kernel

private def box36647_14_gram1045_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1045_run0.bind (run row36647Orientation.signs 3 0x6542425142a6))).map Grid.toRows)
private def box36647_14_gram1045_run8 : Option (Grid 11) := box36647_14_gram1045_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1045_run8_eq : (box36647_14_gram1045_run0.bind (run row36647Orientation.signs 3 0x6542425142a6)) = box36647_14_gram1045_run8 := by decide +kernel

private theorem box36647_14_gram1045_run : box36647_14_gram1043_right.bind (run row36647Orientation.signs 11 0x6542425142a621a661949154615221a6a465a2659564) = box36647_14_gram1045_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x6542425142a621a661949154615221a6a465a2659564 box36647_14_gram1045_run0_eq (box36647_14_gram1045_run8_eq)

def box36647_14_gram1045 : Tree 11 := .close 11 0x6542425142a621a661949154615221a6a465a2659564
private theorem box36647_14_gram1045_checked : box36647_14_gram1045.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1043_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1045_run (by decide +kernel)

def box36647_14_gram1043 : Tree 11 := .split 2 0x42a66194 5 6 (77382656350752) box36647_14_gram1044 box36647_14_gram1045
private theorem box36647_14_gram1043_checked : box36647_14_gram1043.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1042_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1043_run box36647_14_gram1043_left_eq box36647_14_gram1043_right_eq box36647_14_gram1044_checked box36647_14_gram1045_checked

private def box36647_14_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1042_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_14_gram1046_run0 : Option (Grid 11) := box36647_14_gram1046_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1046_run0_eq : (box36647_14_gram1042_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_14_gram1046_run0 := by decide +kernel

private theorem box36647_14_gram1046_run : box36647_14_gram1042_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_14_gram1046_run0 :=
  box36647_14_gram1046_run0_eq

def box36647_14_gram1046 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_14_gram1046_checked : box36647_14_gram1046.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1042_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1046_run (by decide +kernel)

def box36647_14_gram1042 : Tree 11 := .split 1 0x9154 4 6 (-126695877778564) box36647_14_gram1043 box36647_14_gram1046
private theorem box36647_14_gram1042_checked : box36647_14_gram1042.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1041_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1042_run box36647_14_gram1042_left_eq box36647_14_gram1042_right_eq box36647_14_gram1043_checked box36647_14_gram1046_checked

private def box36647_14_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1041_right.bind (run row36647Orientation.signs 3 0x61949154a451))).map Grid.toRows)
private def box36647_14_gram1047_run0 : Option (Grid 11) := box36647_14_gram1047_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1047_run0_eq : (box36647_14_gram1041_right.bind (run row36647Orientation.signs 3 0x61949154a451)) = box36647_14_gram1047_run0 := by decide +kernel

private theorem box36647_14_gram1047_run : box36647_14_gram1041_right.bind (run row36647Orientation.signs 3 0x61949154a451) = box36647_14_gram1047_run0 :=
  box36647_14_gram1047_run0_eq

private def box36647_14_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1047_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1047_left : Option (Grid 11) := box36647_14_gram1047_leftRows.map Grid.ofRows
private theorem box36647_14_gram1047_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1047_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram1047_left := by decide +kernel

private def box36647_14_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1047_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1047_right : Option (Grid 11) := box36647_14_gram1047_rightRows.map Grid.ofRows
private theorem box36647_14_gram1047_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1047_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram1047_right := by decide +kernel

private def box36647_14_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1047_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_14_gram1048_run0 : Option (Grid 11) := box36647_14_gram1048_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1048_run0_eq : (box36647_14_gram1047_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_14_gram1048_run0 := by decide +kernel

private theorem box36647_14_gram1048_run : box36647_14_gram1047_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_14_gram1048_run0 :=
  box36647_14_gram1048_run0_eq

private def box36647_14_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1048_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1048_left : Option (Grid 11) := box36647_14_gram1048_leftRows.map Grid.ofRows
private theorem box36647_14_gram1048_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1048_run0 0 0 5 6 (77382656350752) false = box36647_14_gram1048_left := by decide +kernel

private def box36647_14_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1048_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1048_right : Option (Grid 11) := box36647_14_gram1048_rightRows.map Grid.ofRows
private theorem box36647_14_gram1048_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1048_run0 0 0 5 6 (77382656350752) true = box36647_14_gram1048_right := by decide +kernel

private def box36647_14_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1048_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a6a2654265))).map Grid.toRows)
private def box36647_14_gram1049_run0 : Option (Grid 11) := box36647_14_gram1049_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1049_run0_eq : (box36647_14_gram1048_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a6615221a6a2654265)) = box36647_14_gram1049_run0 := by decide +kernel

private def box36647_14_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1049_run0.bind (run row36647Orientation.signs 2 0x615221a6))).map Grid.toRows)
private def box36647_14_gram1049_run8 : Option (Grid 11) := box36647_14_gram1049_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1049_run8_eq : (box36647_14_gram1049_run0.bind (run row36647Orientation.signs 2 0x615221a6)) = box36647_14_gram1049_run8 := by decide +kernel

private theorem box36647_14_gram1049_run : box36647_14_gram1048_left.bind (run row36647Orientation.signs 10 0x615221a6615221a6615221a6615221a6a2654265) = box36647_14_gram1049_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x615221a6615221a6615221a6615221a6a2654265 box36647_14_gram1049_run0_eq (box36647_14_gram1049_run8_eq)

private def box36647_14_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1049_run8 0 0 4 5 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram1049_left : Option (Grid 11) := box36647_14_gram1049_leftRows.map Grid.ofRows
private theorem box36647_14_gram1049_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1049_run8 0 0 4 5 (139024183135517) false = box36647_14_gram1049_left := by decide +kernel

private def box36647_14_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1049_run8 0 0 4 5 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram1049_right : Option (Grid 11) := box36647_14_gram1049_rightRows.map Grid.ofRows
private theorem box36647_14_gram1049_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1049_run8 0 0 4 5 (139024183135517) true = box36647_14_gram1049_right := by decide +kernel

private def box36647_14_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1049_left.bind (run row36647Orientation.signs 6 0x516461545462615265424251))).map Grid.toRows)
private def box36647_14_gram1050_run0 : Option (Grid 11) := box36647_14_gram1050_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1050_run0_eq : (box36647_14_gram1049_left.bind (run row36647Orientation.signs 6 0x516461545462615265424251)) = box36647_14_gram1050_run0 := by decide +kernel

private theorem box36647_14_gram1050_run : box36647_14_gram1049_left.bind (run row36647Orientation.signs 6 0x516461545462615265424251) = box36647_14_gram1050_run0 :=
  box36647_14_gram1050_run0_eq

def box36647_14_gram1050 : Tree 11 := .close 6 0x516461545462615265424251
private theorem box36647_14_gram1050_checked : box36647_14_gram1050.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1049_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1050_run (by decide +kernel)

private def box36647_14_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1049_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_14_gram1051_run0 : Option (Grid 11) := box36647_14_gram1051_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1051_run0_eq : (box36647_14_gram1049_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_14_gram1051_run0 := by decide +kernel

private theorem box36647_14_gram1051_run : box36647_14_gram1049_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_14_gram1051_run0 :=
  box36647_14_gram1051_run0_eq

def box36647_14_gram1051 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_14_gram1051_checked : box36647_14_gram1051.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1049_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1051_run (by decide +kernel)

def box36647_14_gram1049 : Tree 11 := .split 10 0x615221a6615221a6615221a6615221a6a2654265 4 5 (139024183135517) box36647_14_gram1050 box36647_14_gram1051
private theorem box36647_14_gram1049_checked : box36647_14_gram1049.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1048_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1049_run box36647_14_gram1049_left_eq box36647_14_gram1049_right_eq box36647_14_gram1050_checked box36647_14_gram1051_checked

private def box36647_14_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1048_right.bind (run row36647Orientation.signs 8 0x6542425142a6a465a26521546542425121a661949154615242a621a6a2659564))).map Grid.toRows)
private def box36647_14_gram1052_run0 : Option (Grid 11) := box36647_14_gram1052_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1052_run0_eq : (box36647_14_gram1048_right.bind (run row36647Orientation.signs 8 0x6542425142a6a465a26521546542425121a661949154615242a621a6a2659564)) = box36647_14_gram1052_run0 := by decide +kernel

private def box36647_14_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1052_run0.bind (run row36647Orientation.signs 8 0x6542425142a6a465a265215465424251))).map Grid.toRows)
private def box36647_14_gram1052_run8 : Option (Grid 11) := box36647_14_gram1052_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1052_run8_eq : (box36647_14_gram1052_run0.bind (run row36647Orientation.signs 8 0x6542425142a6a465a265215465424251)) = box36647_14_gram1052_run8 := by decide +kernel

private theorem box36647_14_gram1052_run : box36647_14_gram1048_right.bind (run row36647Orientation.signs 16 0x6542425142a6a465a26521546542425121a661949154615242a621a6a2659564) = box36647_14_gram1052_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6542425142a6a465a26521546542425121a661949154615242a621a6a2659564 box36647_14_gram1052_run0_eq (box36647_14_gram1052_run8_eq)

def box36647_14_gram1052 : Tree 11 := .close 16 0x6542425142a6a465a26521546542425121a661949154615242a621a6a2659564
private theorem box36647_14_gram1052_checked : box36647_14_gram1052.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1048_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1052_run (by decide +kernel)

def box36647_14_gram1048 : Tree 11 := .split 1 0x42a6 5 6 (77382656350752) box36647_14_gram1049 box36647_14_gram1052
private theorem box36647_14_gram1048_checked : box36647_14_gram1048.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1047_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1048_run box36647_14_gram1048_left_eq box36647_14_gram1048_right_eq box36647_14_gram1049_checked box36647_14_gram1052_checked

private def box36647_14_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1047_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_14_gram1053_run0 : Option (Grid 11) := box36647_14_gram1053_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1053_run0_eq : (box36647_14_gram1047_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_14_gram1053_run0 := by decide +kernel

private theorem box36647_14_gram1053_run : box36647_14_gram1047_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_14_gram1053_run0 :=
  box36647_14_gram1053_run0_eq

def box36647_14_gram1053 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_14_gram1053_checked : box36647_14_gram1053.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1047_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1053_run (by decide +kernel)

def box36647_14_gram1047 : Tree 11 := .split 3 0x61949154a451 4 6 (-126695877778564) box36647_14_gram1048 box36647_14_gram1053
private theorem box36647_14_gram1047_checked : box36647_14_gram1047.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1041_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1047_run box36647_14_gram1047_left_eq box36647_14_gram1047_right_eq box36647_14_gram1048_checked box36647_14_gram1053_checked

def box36647_14_gram1041 : Tree 11 := .split 1 0xa265 4 5 (126695877778564) box36647_14_gram1042 box36647_14_gram1047
private theorem box36647_14_gram1041_checked : box36647_14_gram1041.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1037_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1041_run box36647_14_gram1041_left_eq box36647_14_gram1041_right_eq box36647_14_gram1042_checked box36647_14_gram1047_checked

def box36647_14_gram1037 : Tree 11 := .split 1 0x6194 5 6 (52726045636846) box36647_14_gram1038 box36647_14_gram1041
theorem box36647_14_gram1037_checked : box36647_14_gram1037.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram925_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1037_run box36647_14_gram1037_left_eq box36647_14_gram1037_right_eq box36647_14_gram1038_checked box36647_14_gram1041_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
