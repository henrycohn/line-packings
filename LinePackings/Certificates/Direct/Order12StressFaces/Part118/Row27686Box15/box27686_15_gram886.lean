module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram885_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031))).map Grid.toRows)
private def box27686_15_gram886_run0 : Option (Grid 12) := box27686_15_gram886_run0Rows.map Grid.ofRows
private theorem box27686_15_gram886_run0_eq : (box27686_15_gram885_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031)) = box27686_15_gram886_run0 := by decide +kernel

private theorem box27686_15_gram886_run : box27686_15_gram885_left.bind (run row27686Orientation.signs 5 0x4351a941a47154717031) = box27686_15_gram886_run0 :=
  box27686_15_gram886_run0_eq

private def box27686_15_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram886_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram886_left : Option (Grid 12) := box27686_15_gram886_leftRows.map Grid.ofRows
private theorem box27686_15_gram886_left_eq : splitChild? row27686Orientation.signs box27686_15_gram886_run0 0 0 1 10 (137347822306155) false = box27686_15_gram886_left := by decide +kernel

private def box27686_15_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram886_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram886_right : Option (Grid 12) := box27686_15_gram886_rightRows.map Grid.ofRows
private theorem box27686_15_gram886_right_eq : splitChild? row27686Orientation.signs box27686_15_gram886_run0 0 0 1 10 (137347822306155) true = box27686_15_gram886_right := by decide +kernel

private theorem box27686_15_gram887_run : box27686_15_gram886_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram886_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram886_left

private def box27686_15_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram886_left 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram887_left : Option (Grid 12) := box27686_15_gram887_leftRows.map Grid.ofRows
private theorem box27686_15_gram887_left_eq : splitChild? row27686Orientation.signs box27686_15_gram886_left 0 0 3 7 (27468391284405) false = box27686_15_gram887_left := by decide +kernel

private def box27686_15_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram886_left 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram887_right : Option (Grid 12) := box27686_15_gram887_rightRows.map Grid.ofRows
private theorem box27686_15_gram887_right_eq : splitChild? row27686Orientation.signs box27686_15_gram886_left 0 0 3 7 (27468391284405) true = box27686_15_gram887_right := by decide +kernel

private def box27686_15_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram887_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_15_gram888_run0 : Option (Grid 12) := box27686_15_gram888_run0Rows.map Grid.ofRows
private theorem box27686_15_gram888_run0_eq : (box27686_15_gram887_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_15_gram888_run0 := by decide +kernel

private theorem box27686_15_gram888_run : box27686_15_gram887_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_15_gram888_run0 :=
  box27686_15_gram888_run0_eq

private def box27686_15_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram888_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram888_left : Option (Grid 12) := box27686_15_gram888_leftRows.map Grid.ofRows
private theorem box27686_15_gram888_left_eq : splitChild? row27686Orientation.signs box27686_15_gram888_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram888_left := by decide +kernel

private def box27686_15_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram888_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram888_right : Option (Grid 12) := box27686_15_gram888_rightRows.map Grid.ofRows
private theorem box27686_15_gram888_right_eq : splitChild? row27686Orientation.signs box27686_15_gram888_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram888_right := by decide +kernel

private def box27686_15_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram888_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram889_run0 : Option (Grid 12) := box27686_15_gram889_run0Rows.map Grid.ofRows
private theorem box27686_15_gram889_run0_eq : (box27686_15_gram888_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031)) = box27686_15_gram889_run0 := by decide +kernel

private theorem box27686_15_gram889_run : box27686_15_gram888_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031) = box27686_15_gram889_run0 :=
  box27686_15_gram889_run0_eq

def box27686_15_gram889 : Tree 12 := .close 19 0xa094a0848493a9839873a073907380739871a3414031974087a39143a471a371437197417031
private theorem box27686_15_gram889_checked : box27686_15_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram889_run (by decide +kernel)

private def box27686_15_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram888_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a084a98390738073a09180918471a341a490974091748493a98397839873a073907398409740914097a387a38493a9838073a3414031a9408430981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram890_run0 : Option (Grid 12) := box27686_15_gram890_run0Rows.map Grid.ofRows
private theorem box27686_15_gram890_run0_eq : (box27686_15_gram888_right.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a341a490a940a084a98390738073a09180918471a341a490974091748493a98397839873a073907398409740914097a387a38493a9838073a3414031a9408430981087a380a3a0739143a471a37143717031)) = box27686_15_gram890_run0 := by decide +kernel

private def box27686_15_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram890_run0.bind (run row27686Orientation.signs 13 0x93a8a39898a3a983a341a490a940a084a98390738073a0918091))).map Grid.toRows)
private def box27686_15_gram890_run32 : Option (Grid 12) := box27686_15_gram890_run32Rows.map Grid.ofRows
private theorem box27686_15_gram890_run32_eq : (box27686_15_gram890_run0.bind (run row27686Orientation.signs 13 0x93a8a39898a3a983a341a490a940a084a98390738073a0918091)) = box27686_15_gram890_run32 := by decide +kernel

private theorem box27686_15_gram890_run : box27686_15_gram888_right.bind (run row27686Orientation.signs 45 0x93a8a39898a3a983a341a490a940a084a98390738073a09180918471a341a490974091748493a98397839873a073907398409740914097a387a38493a9838073a3414031a9408430981087a380a3a0739143a471a37143717031) = box27686_15_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x93a8a39898a3a983a341a490a940a084a98390738073a09180918471a341a490974091748493a98397839873a073907398409740914097a387a38493a9838073a3414031a9408430981087a380a3a0739143a471a37143717031 box27686_15_gram890_run0_eq (box27686_15_gram890_run32_eq)

def box27686_15_gram890 : Tree 12 := .close 45 0x93a8a39898a3a983a341a490a940a084a98390738073a09180918471a341a490974091748493a98397839873a073907398409740914097a387a38493a9838073a3414031a9408430981087a380a3a0739143a471a37143717031
private theorem box27686_15_gram890_checked : box27686_15_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram890_run (by decide +kernel)

def box27686_15_gram888 : Tree 12 := .split 3 0x403191434371 1 7 (-102650048262245) box27686_15_gram889 box27686_15_gram890
private theorem box27686_15_gram888_checked : box27686_15_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram888_run box27686_15_gram888_left_eq box27686_15_gram888_right_eq box27686_15_gram889_checked box27686_15_gram890_checked

private def box27686_15_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram887_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_15_gram891_run0 : Option (Grid 12) := box27686_15_gram891_run0Rows.map Grid.ofRows
private theorem box27686_15_gram891_run0_eq : (box27686_15_gram887_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_15_gram891_run0 := by decide +kernel

private theorem box27686_15_gram891_run : box27686_15_gram887_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_15_gram891_run0 :=
  box27686_15_gram891_run0_eq

private def box27686_15_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram891_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram891_left : Option (Grid 12) := box27686_15_gram891_leftRows.map Grid.ofRows
private theorem box27686_15_gram891_left_eq : splitChild? row27686Orientation.signs box27686_15_gram891_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram891_left := by decide +kernel

private def box27686_15_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram891_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram891_right : Option (Grid 12) := box27686_15_gram891_rightRows.map Grid.ofRows
private theorem box27686_15_gram891_right_eq : splitChild? row27686Orientation.signs box27686_15_gram891_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram891_right := by decide +kernel

private def box27686_15_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram891_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram892_run0 : Option (Grid 12) := box27686_15_gram892_run0Rows.map Grid.ofRows
private theorem box27686_15_gram892_run0_eq : (box27686_15_gram891_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a39143a471a37143717031)) = box27686_15_gram892_run0 := by decide +kernel

private theorem box27686_15_gram892_run : box27686_15_gram891_left.bind (run row27686Orientation.signs 12 0xa094a983a0739871a341974087a39143a471a37143717031) = box27686_15_gram892_run0 :=
  box27686_15_gram892_run0_eq

def box27686_15_gram892 : Tree 12 := .close 12 0xa094a983a0739871a341974087a39143a471a37143717031
private theorem box27686_15_gram892_checked : box27686_15_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram892_run (by decide +kernel)

private def box27686_15_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram891_right.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a0918091a341a4909740917497a387a38493a9839871a3414031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram893_run0 : Option (Grid 12) := box27686_15_gram893_run0Rows.map Grid.ofRows
private theorem box27686_15_gram893_run0_eq : (box27686_15_gram891_right.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a0918091a341a4909740917497a387a38493a9839871a3414031a940974087a3a0739143a471a37143717031)) = box27686_15_gram893_run0 := by decide +kernel

private theorem box27686_15_gram893_run : box27686_15_gram891_right.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a0918091a341a4909740917497a387a38493a9839871a3414031a940974087a3a0739143a471a37143717031) = box27686_15_gram893_run0 :=
  box27686_15_gram893_run0_eq

def box27686_15_gram893 : Tree 12 := .close 28 0xa094a084a983987390738073a0918091a341a4909740917497a387a38493a9839871a3414031a940974087a3a0739143a471a37143717031
private theorem box27686_15_gram893_checked : box27686_15_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram893_run (by decide +kernel)

def box27686_15_gram891 : Tree 12 := .split 4 0x9731403191434371 1 7 (-102650048262245) box27686_15_gram892 box27686_15_gram893
private theorem box27686_15_gram891_checked : box27686_15_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram891_run box27686_15_gram891_left_eq box27686_15_gram891_right_eq box27686_15_gram892_checked box27686_15_gram893_checked

def box27686_15_gram887 : Tree 12 := .split 0 0x0 3 7 (27468391284405) box27686_15_gram888 box27686_15_gram891
private theorem box27686_15_gram887_checked : box27686_15_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram887_run box27686_15_gram887_left_eq box27686_15_gram887_right_eq box27686_15_gram888_checked box27686_15_gram891_checked

private def box27686_15_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram886_right.bind (run row27686Orientation.signs 5 0xa0519541a341507375a1))).map Grid.toRows)
private def box27686_15_gram894_run0 : Option (Grid 12) := box27686_15_gram894_run0Rows.map Grid.ofRows
private theorem box27686_15_gram894_run0_eq : (box27686_15_gram886_right.bind (run row27686Orientation.signs 5 0xa0519541a341507375a1)) = box27686_15_gram894_run0 := by decide +kernel

private theorem box27686_15_gram894_run : box27686_15_gram886_right.bind (run row27686Orientation.signs 5 0xa0519541a341507375a1) = box27686_15_gram894_run0 :=
  box27686_15_gram894_run0_eq

private def box27686_15_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram894_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram894_left : Option (Grid 12) := box27686_15_gram894_leftRows.map Grid.ofRows
private theorem box27686_15_gram894_left_eq : splitChild? row27686Orientation.signs box27686_15_gram894_run0 0 0 3 7 (27468391284405) false = box27686_15_gram894_left := by decide +kernel

private def box27686_15_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram894_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram894_right : Option (Grid 12) := box27686_15_gram894_rightRows.map Grid.ofRows
private theorem box27686_15_gram894_right_eq : splitChild? row27686Orientation.signs box27686_15_gram894_run0 0 0 3 7 (27468391284405) true = box27686_15_gram894_right := by decide +kernel

private def box27686_15_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram894_left.bind (run row27686Orientation.signs 4 0x403187a391434371))).map Grid.toRows)
private def box27686_15_gram895_run0 : Option (Grid 12) := box27686_15_gram895_run0Rows.map Grid.ofRows
private theorem box27686_15_gram895_run0_eq : (box27686_15_gram894_left.bind (run row27686Orientation.signs 4 0x403187a391434371)) = box27686_15_gram895_run0 := by decide +kernel

private theorem box27686_15_gram895_run : box27686_15_gram894_left.bind (run row27686Orientation.signs 4 0x403187a391434371) = box27686_15_gram895_run0 :=
  box27686_15_gram895_run0_eq

private def box27686_15_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram895_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram895_left : Option (Grid 12) := box27686_15_gram895_leftRows.map Grid.ofRows
private theorem box27686_15_gram895_left_eq : splitChild? row27686Orientation.signs box27686_15_gram895_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram895_left := by decide +kernel

private def box27686_15_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram895_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram895_right : Option (Grid 12) := box27686_15_gram895_rightRows.map Grid.ofRows
private theorem box27686_15_gram895_right_eq : splitChild? row27686Orientation.signs box27686_15_gram895_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram895_right := by decide +kernel

private def box27686_15_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram895_left.bind (run row27686Orientation.signs 16 0x984084a787a387938493a341403132709740981080739143a471437197417031))).map Grid.toRows)
private def box27686_15_gram896_run0 : Option (Grid 12) := box27686_15_gram896_run0Rows.map Grid.ofRows
private theorem box27686_15_gram896_run0_eq : (box27686_15_gram895_left.bind (run row27686Orientation.signs 16 0x984084a787a387938493a341403132709740981080739143a471437197417031)) = box27686_15_gram896_run0 := by decide +kernel

private theorem box27686_15_gram896_run : box27686_15_gram895_left.bind (run row27686Orientation.signs 16 0x984084a787a387938493a341403132709740981080739143a471437197417031) = box27686_15_gram896_run0 :=
  box27686_15_gram896_run0_eq

private def box27686_15_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram896_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram896_left : Option (Grid 12) := box27686_15_gram896_leftRows.map Grid.ofRows
private theorem box27686_15_gram896_left_eq : splitChild? row27686Orientation.signs box27686_15_gram896_run0 0 0 1 10 (148913746987458) false = box27686_15_gram896_left := by decide +kernel

private def box27686_15_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram896_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram896_right : Option (Grid 12) := box27686_15_gram896_rightRows.map Grid.ofRows
private theorem box27686_15_gram896_right_eq : splitChild? row27686Orientation.signs box27686_15_gram896_run0 0 0 1 10 (148913746987458) true = box27686_15_gram896_right := by decide +kernel

private def box27686_15_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram896_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051))).map Grid.toRows)
private def box27686_15_gram897_run0 : Option (Grid 12) := box27686_15_gram897_run0Rows.map Grid.ofRows
private theorem box27686_15_gram897_run0_eq : (box27686_15_gram896_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051)) = box27686_15_gram897_run0 := by decide +kernel

private theorem box27686_15_gram897_run : box27686_15_gram896_left.bind (run row27686Orientation.signs 7 0xa094a983a0739073a341a471a051) = box27686_15_gram897_run0 :=
  box27686_15_gram897_run0_eq

def box27686_15_gram897 : Tree 12 := .close 7 0xa094a983a0739073a341a471a051
private theorem box27686_15_gram897_checked : box27686_15_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram897_run (by decide +kernel)

private def box27686_15_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram896_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b398b7839873a9409740b79487a390a3a9835273a073a341a94075a1a471a051))).map Grid.toRows)
private def box27686_15_gram898_run0 : Option (Grid 12) := box27686_15_gram898_run0Rows.map Grid.ofRows
private theorem box27686_15_gram898_run0_eq : (box27686_15_gram896_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b398b7839873a9409740b79487a390a3a9835273a073a341a94075a1a471a051)) = box27686_15_gram898_run0 := by decide +kernel

private theorem box27686_15_gram898_run : box27686_15_gram896_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a273b3a9b398b7839873a9409740b79487a390a3a9835273a073a341a94075a1a471a051) = box27686_15_gram898_run0 :=
  box27686_15_gram898_run0_eq

def box27686_15_gram898 : Tree 12 := .close 21 0x52b6b2a3b573a273b3a9b398b7839873a9409740b79487a390a3a9835273a073a341a94075a1a471a051
private theorem box27686_15_gram898_checked : box27686_15_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram898_run (by decide +kernel)

def box27686_15_gram896 : Tree 12 := .split 16 0x984084a787a387938493a341403132709740981080739143a471437197417031 1 10 (148913746987458) box27686_15_gram897 box27686_15_gram898
private theorem box27686_15_gram896_checked : box27686_15_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram896_run box27686_15_gram896_left_eq box27686_15_gram896_right_eq box27686_15_gram897_checked box27686_15_gram898_checked

private def box27686_15_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram895_right.bind (run row27686Orientation.signs 18 0x984084a787938493927380739871a940974087a3a073a34140313270a471437197417031))).map Grid.toRows)
private def box27686_15_gram899_run0 : Option (Grid 12) := box27686_15_gram899_run0Rows.map Grid.ofRows
private theorem box27686_15_gram899_run0_eq : (box27686_15_gram895_right.bind (run row27686Orientation.signs 18 0x984084a787938493927380739871a940974087a3a073a34140313270a471437197417031)) = box27686_15_gram899_run0 := by decide +kernel

private theorem box27686_15_gram899_run : box27686_15_gram895_right.bind (run row27686Orientation.signs 18 0x984084a787938493927380739871a940974087a3a073a34140313270a471437197417031) = box27686_15_gram899_run0 :=
  box27686_15_gram899_run0_eq

private def box27686_15_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram899_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram899_left : Option (Grid 12) := box27686_15_gram899_leftRows.map Grid.ofRows
private theorem box27686_15_gram899_left_eq : splitChild? row27686Orientation.signs box27686_15_gram899_run0 0 0 1 10 (148913746987458) false = box27686_15_gram899_left := by decide +kernel

private def box27686_15_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram899_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram899_right : Option (Grid 12) := box27686_15_gram899_rightRows.map Grid.ofRows
private theorem box27686_15_gram899_right_eq : splitChild? row27686Orientation.signs box27686_15_gram899_run0 0 0 1 10 (148913746987458) true = box27686_15_gram899_right := by decide +kernel

private def box27686_15_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram899_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573b7929740b3a9b398b79497a392a390a3a9839873a27352735371a34192a0a94087a390a3a983a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_15_gram900_run0 : Option (Grid 12) := box27686_15_gram900_run0Rows.map Grid.ofRows
private theorem box27686_15_gram900_run0_eq : (box27686_15_gram899_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573b7929740b3a9b398b79497a392a390a3a9839873a27352735371a34192a0a94087a390a3a983a07375a1a471a371a051a341)) = box27686_15_gram900_run0 := by decide +kernel

private theorem box27686_15_gram900_run : box27686_15_gram899_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573b7929740b3a9b398b79497a392a390a3a9839873a27352735371a34192a0a94087a390a3a983a07375a1a471a371a051a341) = box27686_15_gram900_run0 :=
  box27686_15_gram900_run0_eq

def box27686_15_gram900 : Tree 12 := .close 29 0x52b6b2a3ba83b573b7929740b3a9b398b79497a392a390a3a9839873a27352735371a34192a0a94087a390a3a983a07375a1a471a371a051a341
private theorem box27686_15_gram900_checked : box27686_15_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram900_run (by decide +kernel)

private def box27686_15_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram899_right.bind (run row27686Orientation.signs 3 0xa34161a5a471))).map Grid.toRows)
private def box27686_15_gram901_run0 : Option (Grid 12) := box27686_15_gram901_run0Rows.map Grid.ofRows
private theorem box27686_15_gram901_run0_eq : (box27686_15_gram899_right.bind (run row27686Orientation.signs 3 0xa34161a5a471)) = box27686_15_gram901_run0 := by decide +kernel

private theorem box27686_15_gram901_run : box27686_15_gram899_right.bind (run row27686Orientation.signs 3 0xa34161a5a471) = box27686_15_gram901_run0 :=
  box27686_15_gram901_run0_eq

private def box27686_15_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram901_run0 0 0 3 7 (21492558647419) false).map Grid.toRows)
private def box27686_15_gram901_left : Option (Grid 12) := box27686_15_gram901_leftRows.map Grid.ofRows
private theorem box27686_15_gram901_left_eq : splitChild? row27686Orientation.signs box27686_15_gram901_run0 0 0 3 7 (21492558647419) false = box27686_15_gram901_left := by decide +kernel

private def box27686_15_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram901_run0 0 0 3 7 (21492558647419) true).map Grid.toRows)
private def box27686_15_gram901_right : Option (Grid 12) := box27686_15_gram901_rightRows.map Grid.ofRows
private theorem box27686_15_gram901_right_eq : splitChild? row27686Orientation.signs box27686_15_gram901_run0 0 0 3 7 (21492558647419) true = box27686_15_gram901_right := by decide +kernel

private def box27686_15_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram901_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974061a591738173907376a2a6219740914061a587939873a273827321739073a3414031a6213270974087a38793a2732173437170313270))).map Grid.toRows)
private def box27686_15_gram902_run0 : Option (Grid 12) := box27686_15_gram902_run0Rows.map Grid.ofRows
private theorem box27686_15_gram902_run0_eq : (box27686_15_gram901_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974061a591738173907376a2a6219740914061a587939873a273827321739073a3414031a6213270974087a38793a2732173437170313270)) = box27686_15_gram902_run0 := by decide +kernel

private def box27686_15_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram902_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_15_gram902_run32 : Option (Grid 12) := box27686_15_gram902_run32Rows.map Grid.ofRows
private theorem box27686_15_gram902_run32_eq : (box27686_15_gram902_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_15_gram902_run32 := by decide +kernel

private theorem box27686_15_gram902_run : box27686_15_gram901_left.bind (run row27686Orientation.signs 34 0x96b898b69873967186217621974061a591738173907376a2a6219740914061a587939873a273827321739073a3414031a6213270974087a38793a2732173437170313270) = box27686_15_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b69873967186217621974061a591738173907376a2a6219740914061a587939873a273827321739073a3414031a6213270974087a38793a2732173437170313270 box27686_15_gram902_run0_eq (box27686_15_gram902_run32_eq)

def box27686_15_gram902 : Tree 12 := .close 34 0x96b898b69873967186217621974061a591738173907376a2a6219740914061a587939873a273827321739073a3414031a6213270974087a38793a2732173437170313270
private theorem box27686_15_gram902_checked : box27686_15_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram901_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram902_run (by decide +kernel)

private def box27686_15_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram901_right.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a58193987382739173907376a2a6219740914061a5217390734031a621327087a3a2732173437170313270))).map Grid.toRows)
private def box27686_15_gram903_run0 : Option (Grid 12) := box27686_15_gram903_run0Rows.map Grid.ofRows
private theorem box27686_15_gram903_run0_eq : (box27686_15_gram901_right.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a58193987382739173907376a2a6219740914061a5217390734031a621327087a3a2732173437170313270)) = box27686_15_gram903_run0 := by decide +kernel

private theorem box27686_15_gram903_run : box27686_15_gram901_right.bind (run row27686Orientation.signs 28 0x96b898b6967186217621974061a58193987382739173907376a2a6219740914061a5217390734031a621327087a3a2732173437170313270) = box27686_15_gram903_run0 :=
  box27686_15_gram903_run0_eq

def box27686_15_gram903 : Tree 12 := .close 28 0x96b898b6967186217621974061a58193987382739173907376a2a6219740914061a5217390734031a621327087a3a2732173437170313270
private theorem box27686_15_gram903_checked : box27686_15_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram901_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram903_run (by decide +kernel)

def box27686_15_gram901 : Tree 12 := .split 3 0xa34161a5a471 3 7 (21492558647419) box27686_15_gram902 box27686_15_gram903
private theorem box27686_15_gram901_checked : box27686_15_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram899_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram901_run box27686_15_gram901_left_eq box27686_15_gram901_right_eq box27686_15_gram902_checked box27686_15_gram903_checked

def box27686_15_gram899 : Tree 12 := .split 18 0x984084a787938493927380739871a940974087a3a073a34140313270a471437197417031 1 10 (148913746987458) box27686_15_gram900 box27686_15_gram901
private theorem box27686_15_gram899_checked : box27686_15_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram899_run box27686_15_gram899_left_eq box27686_15_gram899_right_eq box27686_15_gram900_checked box27686_15_gram901_checked

def box27686_15_gram895 : Tree 12 := .split 4 0x403187a391434371 1 7 (-102650048262245) box27686_15_gram896 box27686_15_gram899
private theorem box27686_15_gram895_checked : box27686_15_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram894_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram895_run box27686_15_gram895_left_eq box27686_15_gram895_right_eq box27686_15_gram896_checked box27686_15_gram899_checked

private def box27686_15_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram894_right.bind (run row27686Orientation.signs 5 0x97a387a3a341a9404371))).map Grid.toRows)
private def box27686_15_gram904_run0 : Option (Grid 12) := box27686_15_gram904_run0Rows.map Grid.ofRows
private theorem box27686_15_gram904_run0_eq : (box27686_15_gram894_right.bind (run row27686Orientation.signs 5 0x97a387a3a341a9404371)) = box27686_15_gram904_run0 := by decide +kernel

private theorem box27686_15_gram904_run : box27686_15_gram894_right.bind (run row27686Orientation.signs 5 0x97a387a3a341a9404371) = box27686_15_gram904_run0 :=
  box27686_15_gram904_run0_eq

private def box27686_15_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram904_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram904_left : Option (Grid 12) := box27686_15_gram904_leftRows.map Grid.ofRows
private theorem box27686_15_gram904_left_eq : splitChild? row27686Orientation.signs box27686_15_gram904_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram904_left := by decide +kernel

private def box27686_15_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram904_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram904_right : Option (Grid 12) := box27686_15_gram904_rightRows.map Grid.ofRows
private theorem box27686_15_gram904_right_eq : splitChild? row27686Orientation.signs box27686_15_gram904_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram904_right := by decide +kernel

private def box27686_15_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram904_left.bind (run row27686Orientation.signs 21 0xb783a940b3989873974090739840974084a787a38493a073a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_15_gram905_run0 : Option (Grid 12) := box27686_15_gram905_run0Rows.map Grid.ofRows
private theorem box27686_15_gram905_run0_eq : (box27686_15_gram904_left.bind (run row27686Orientation.signs 21 0xb783a940b3989873974090739840974084a787a38493a073a34140313270981080739143a47143717031)) = box27686_15_gram905_run0 := by decide +kernel

private theorem box27686_15_gram905_run : box27686_15_gram904_left.bind (run row27686Orientation.signs 21 0xb783a940b3989873974090739840974084a787a38493a073a34140313270981080739143a47143717031) = box27686_15_gram905_run0 :=
  box27686_15_gram905_run0_eq

private def box27686_15_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram905_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram905_left : Option (Grid 12) := box27686_15_gram905_leftRows.map Grid.ofRows
private theorem box27686_15_gram905_left_eq : splitChild? row27686Orientation.signs box27686_15_gram905_run0 0 0 1 10 (148913746987458) false = box27686_15_gram905_left := by decide +kernel

private def box27686_15_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram905_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram905_right : Option (Grid 12) := box27686_15_gram905_rightRows.map Grid.ofRows
private theorem box27686_15_gram905_right_eq : splitChild? row27686Orientation.signs box27686_15_gram905_run0 0 0 1 10 (148913746987458) true = box27686_15_gram905_right := by decide +kernel

private def box27686_15_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram905_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_15_gram906_run0 : Option (Grid 12) := box27686_15_gram906_run0Rows.map Grid.ofRows
private theorem box27686_15_gram906_run0_eq : (box27686_15_gram905_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_15_gram906_run0 := by decide +kernel

private theorem box27686_15_gram906_run : box27686_15_gram905_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_15_gram906_run0 :=
  box27686_15_gram906_run0_eq

def box27686_15_gram906 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_15_gram906_checked : box27686_15_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram906_run (by decide +kernel)

private def box27686_15_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram905_right.bind (run row27686Orientation.signs 17 0x52b6b2a3ba83b573a27352735371a34132a0a490b3a9b794a983a27375a1a051a341))).map Grid.toRows)
private def box27686_15_gram907_run0 : Option (Grid 12) := box27686_15_gram907_run0Rows.map Grid.ofRows
private theorem box27686_15_gram907_run0_eq : (box27686_15_gram905_right.bind (run row27686Orientation.signs 17 0x52b6b2a3ba83b573a27352735371a34132a0a490b3a9b794a983a27375a1a051a341)) = box27686_15_gram907_run0 := by decide +kernel

private theorem box27686_15_gram907_run : box27686_15_gram905_right.bind (run row27686Orientation.signs 17 0x52b6b2a3ba83b573a27352735371a34132a0a490b3a9b794a983a27375a1a051a341) = box27686_15_gram907_run0 :=
  box27686_15_gram907_run0_eq

def box27686_15_gram907 : Tree 12 := .close 17 0x52b6b2a3ba83b573a27352735371a34132a0a490b3a9b794a983a27375a1a051a341
private theorem box27686_15_gram907_checked : box27686_15_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram907_run (by decide +kernel)

def box27686_15_gram905 : Tree 12 := .split 21 0xb783a940b3989873974090739840974084a787a38493a073a34140313270981080739143a47143717031 1 10 (148913746987458) box27686_15_gram906 box27686_15_gram907
private theorem box27686_15_gram905_checked : box27686_15_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram904_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram905_run box27686_15_gram905_left_eq box27686_15_gram905_right_eq box27686_15_gram906_checked box27686_15_gram907_checked

private def box27686_15_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram904_right.bind (run row27686Orientation.signs 17 0x9273a940984084a787a384932173a073a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_15_gram908_run0 : Option (Grid 12) := box27686_15_gram908_run0Rows.map Grid.ofRows
private theorem box27686_15_gram908_run0_eq : (box27686_15_gram904_right.bind (run row27686Orientation.signs 17 0x9273a940984084a787a384932173a073a34140313270981080739143a47143717031)) = box27686_15_gram908_run0 := by decide +kernel

private theorem box27686_15_gram908_run : box27686_15_gram904_right.bind (run row27686Orientation.signs 17 0x9273a940984084a787a384932173a073a34140313270981080739143a47143717031) = box27686_15_gram908_run0 :=
  box27686_15_gram908_run0_eq

private def box27686_15_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram908_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram908_left : Option (Grid 12) := box27686_15_gram908_leftRows.map Grid.ofRows
private theorem box27686_15_gram908_left_eq : splitChild? row27686Orientation.signs box27686_15_gram908_run0 0 0 1 10 (148913746987458) false = box27686_15_gram908_left := by decide +kernel

private def box27686_15_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram908_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram908_right : Option (Grid 12) := box27686_15_gram908_rightRows.map Grid.ofRows
private theorem box27686_15_gram908_right_eq : splitChild? row27686Orientation.signs box27686_15_gram908_run0 0 0 1 10 (148913746987458) true = box27686_15_gram908_right := by decide +kernel

private def box27686_15_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram908_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a940974087a3a471a341))).map Grid.toRows)
private def box27686_15_gram909_run0 : Option (Grid 12) := box27686_15_gram909_run0Rows.map Grid.ofRows
private theorem box27686_15_gram909_run0_eq : (box27686_15_gram908_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a940974087a3a471a341)) = box27686_15_gram909_run0 := by decide +kernel

private theorem box27686_15_gram909_run : box27686_15_gram908_left.bind (run row27686Orientation.signs 10 0x93a898a3a9839873a341a940974087a3a471a341) = box27686_15_gram909_run0 :=
  box27686_15_gram909_run0_eq

def box27686_15_gram909 : Tree 12 := .close 10 0x93a898a3a9839873a341a940974087a3a471a341
private theorem box27686_15_gram909_checked : box27686_15_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram909_run (by decide +kernel)

private def box27686_15_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram908_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a27382739173217376929672a62192a032a0a940974061a587a392a390a38793a983a2732173a07376a2a341a62132a0a940974061a5a67590a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram910_run0 : Option (Grid 12) := box27686_15_gram910_run0Rows.map Grid.ofRows
private theorem box27686_15_gram910_run0_eq : (box27686_15_gram908_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a27382739173217376929672a62192a032a0a940974061a587a392a390a38793a983a2732173a07376a2a341a62132a0a940974061a5a67590a3a983a273a07375a1a471a051a341)) = box27686_15_gram910_run0 := by decide +kernel

private def box27686_15_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram910_run0.bind (run row27686Orientation.signs 20 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a273827391732173))).map Grid.toRows)
private def box27686_15_gram910_run32 : Option (Grid 12) := box27686_15_gram910_run32Rows.map Grid.ofRows
private theorem box27686_15_gram910_run32_eq : (box27686_15_gram910_run0.bind (run row27686Orientation.signs 20 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a273827391732173)) = box27686_15_gram910_run32 := by decide +kernel

private theorem box27686_15_gram910_run : box27686_15_gram908_right.bind (run row27686Orientation.signs 52 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a27382739173217376929672a62192a032a0a940974061a587a392a390a38793a983a2732173a07376a2a341a62132a0a940974061a5a67590a3a983a273a07375a1a471a051a341) = box27686_15_gram910_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a27382739173217376929672a62192a032a0a940974061a587a392a390a38793a983a2732173a07376a2a341a62132a0a940974061a5a67590a3a983a273a07375a1a471a051a341 box27686_15_gram910_run0_eq (box27686_15_gram910_run32_eq)

def box27686_15_gram910 : Tree 12 := .close 52 0x98b696718621762186b996a561a596719571a6219740914061a590a398739573a27382739173217376929672a62192a032a0a940974061a587a392a390a38793a983a2732173a07376a2a341a62132a0a940974061a5a67590a3a983a273a07375a1a471a051a341
private theorem box27686_15_gram910_checked : box27686_15_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram908_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram910_run (by decide +kernel)

def box27686_15_gram908 : Tree 12 := .split 17 0x9273a940984084a787a384932173a073a34140313270981080739143a47143717031 1 10 (148913746987458) box27686_15_gram909 box27686_15_gram910
private theorem box27686_15_gram908_checked : box27686_15_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram904_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram908_run box27686_15_gram908_left_eq box27686_15_gram908_right_eq box27686_15_gram909_checked box27686_15_gram910_checked

def box27686_15_gram904 : Tree 12 := .split 5 0x97a387a3a341a9404371 1 7 (-102650048262245) box27686_15_gram905 box27686_15_gram908
private theorem box27686_15_gram904_checked : box27686_15_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram904_run box27686_15_gram904_left_eq box27686_15_gram904_right_eq box27686_15_gram905_checked box27686_15_gram908_checked

def box27686_15_gram894 : Tree 12 := .split 5 0xa0519541a341507375a1 3 7 (27468391284405) box27686_15_gram895 box27686_15_gram904
private theorem box27686_15_gram894_checked : box27686_15_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram894_run box27686_15_gram894_left_eq box27686_15_gram894_right_eq box27686_15_gram895_checked box27686_15_gram904_checked

def box27686_15_gram886 : Tree 12 := .split 5 0x4351a941a47154717031 1 10 (137347822306155) box27686_15_gram887 box27686_15_gram894
theorem box27686_15_gram886_checked : box27686_15_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram885_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram886_run box27686_15_gram886_left_eq box27686_15_gram886_right_eq box27686_15_gram887_checked box27686_15_gram894_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
