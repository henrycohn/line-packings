module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box03.Bounds

/-! # Gram checks for row 27516 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_3_gram20_run : box27516_3_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram0_right

private def box27516_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram0_right 0 0 1 9 (126192800193955) false).map Grid.toRows)
private def box27516_3_gram20_left : Option (Grid 12) := box27516_3_gram20_leftRows.map Grid.ofRows
private theorem box27516_3_gram20_left_eq : splitChild? row27516Orientation.signs box27516_3_gram0_right 0 0 1 9 (126192800193955) false = box27516_3_gram20_left := by decide +kernel

private def box27516_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram0_right 0 0 1 9 (126192800193955) true).map Grid.toRows)
private def box27516_3_gram20_right : Option (Grid 12) := box27516_3_gram20_rightRows.map Grid.ofRows
private theorem box27516_3_gram20_right_eq : splitChild? row27516Orientation.signs box27516_3_gram0_right 0 0 1 9 (126192800193955) true = box27516_3_gram20_right := by decide +kernel

private def box27516_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_3_gram21_run0 : Option (Grid 12) := box27516_3_gram21_run0Rows.map Grid.ofRows
private theorem box27516_3_gram21_run0_eq : (box27516_3_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_3_gram21_run0 := by decide +kernel

private theorem box27516_3_gram21_run : box27516_3_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_3_gram21_run0 :=
  box27516_3_gram21_run0_eq

private def box27516_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram21_run0 0 0 5 9 (-60104546477701) false).map Grid.toRows)
private def box27516_3_gram21_left : Option (Grid 12) := box27516_3_gram21_leftRows.map Grid.ofRows
private theorem box27516_3_gram21_left_eq : splitChild? row27516Orientation.signs box27516_3_gram21_run0 0 0 5 9 (-60104546477701) false = box27516_3_gram21_left := by decide +kernel

private def box27516_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram21_run0 0 0 5 9 (-60104546477701) true).map Grid.toRows)
private def box27516_3_gram21_right : Option (Grid 12) := box27516_3_gram21_rightRows.map Grid.ofRows
private theorem box27516_3_gram21_right_eq : splitChild? row27516Orientation.signs box27516_3_gram21_run0 0 0 5 9 (-60104546477701) true = box27516_3_gram21_right := by decide +kernel

private def box27516_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram21_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_3_gram22_run0 : Option (Grid 12) := box27516_3_gram22_run0Rows.map Grid.ofRows
private theorem box27516_3_gram22_run0_eq : (box27516_3_gram21_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_3_gram22_run0 := by decide +kernel

private theorem box27516_3_gram22_run : box27516_3_gram21_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_3_gram22_run0 :=
  box27516_3_gram22_run0_eq

private def box27516_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram22_run0 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27516_3_gram22_left : Option (Grid 12) := box27516_3_gram22_leftRows.map Grid.ofRows
private theorem box27516_3_gram22_left_eq : splitChild? row27516Orientation.signs box27516_3_gram22_run0 0 0 1 9 (86656386907810) false = box27516_3_gram22_left := by decide +kernel

private def box27516_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram22_run0 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27516_3_gram22_right : Option (Grid 12) := box27516_3_gram22_rightRows.map Grid.ofRows
private theorem box27516_3_gram22_right_eq : splitChild? row27516Orientation.signs box27516_3_gram22_run0 0 0 1 9 (86656386907810) true = box27516_3_gram22_right := by decide +kernel

private def box27516_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram22_left.bind (run row27516Orientation.signs 19 0x7341506187417190706276918491719060948193706276919031403160949184849143919641))).map Grid.toRows)
private def box27516_3_gram23_run0 : Option (Grid 12) := box27516_3_gram23_run0Rows.map Grid.ofRows
private theorem box27516_3_gram23_run0_eq : (box27516_3_gram22_left.bind (run row27516Orientation.signs 19 0x7341506187417190706276918491719060948193706276919031403160949184849143919641)) = box27516_3_gram23_run0 := by decide +kernel

private theorem box27516_3_gram23_run : box27516_3_gram22_left.bind (run row27516Orientation.signs 19 0x7341506187417190706276918491719060948193706276919031403160949184849143919641) = box27516_3_gram23_run0 :=
  box27516_3_gram23_run0_eq

private def box27516_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram23_run0 0 0 5 9 (-81742687138230) false).map Grid.toRows)
private def box27516_3_gram23_left : Option (Grid 12) := box27516_3_gram23_leftRows.map Grid.ofRows
private theorem box27516_3_gram23_left_eq : splitChild? row27516Orientation.signs box27516_3_gram23_run0 0 0 5 9 (-81742687138230) false = box27516_3_gram23_left := by decide +kernel

private def box27516_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram23_run0 0 0 5 9 (-81742687138230) true).map Grid.toRows)
private def box27516_3_gram23_right : Option (Grid 12) := box27516_3_gram23_rightRows.map Grid.ofRows
private theorem box27516_3_gram23_right_eq : splitChild? row27516Orientation.signs box27516_3_gram23_run0 0 0 5 9 (-81742687138230) true = box27516_3_gram23_right := by decide +kernel

private theorem box27516_3_gram24_run : box27516_3_gram23_left.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram23_left :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram23_left

private def box27516_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram23_left 0 0 1 9 (67359591407578) false).map Grid.toRows)
private def box27516_3_gram24_left : Option (Grid 12) := box27516_3_gram24_leftRows.map Grid.ofRows
private theorem box27516_3_gram24_left_eq : splitChild? row27516Orientation.signs box27516_3_gram23_left 0 0 1 9 (67359591407578) false = box27516_3_gram24_left := by decide +kernel

private def box27516_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram23_left 0 0 1 9 (67359591407578) true).map Grid.toRows)
private def box27516_3_gram24_right : Option (Grid 12) := box27516_3_gram24_rightRows.map Grid.ofRows
private theorem box27516_3_gram24_right_eq : splitChild? row27516Orientation.signs box27516_3_gram23_left 0 0 1 9 (67359591407578) true = box27516_3_gram24_right := by decide +kernel

private def box27516_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram24_left.bind (run row27516Orientation.signs 14 0x70a8a095a98585938093a0837062769185915391a091809150919041))).map Grid.toRows)
private def box27516_3_gram25_run0 : Option (Grid 12) := box27516_3_gram25_run0Rows.map Grid.ofRows
private theorem box27516_3_gram25_run0_eq : (box27516_3_gram24_left.bind (run row27516Orientation.signs 14 0x70a8a095a98585938093a0837062769185915391a091809150919041)) = box27516_3_gram25_run0 := by decide +kernel

private theorem box27516_3_gram25_run : box27516_3_gram24_left.bind (run row27516Orientation.signs 14 0x70a8a095a98585938093a0837062769185915391a091809150919041) = box27516_3_gram25_run0 :=
  box27516_3_gram25_run0_eq

def box27516_3_gram25 : Tree 12 := .close 14 0x70a8a095a98585938093a0837062769185915391a091809150919041
private theorem box27516_3_gram25_checked : box27516_3_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram25_run (by decide +kernel)

private def box27516_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram24_right.bind (run row27516Orientation.signs 13 0x87a5859187417590719075a88593819370627691539150919031))).map Grid.toRows)
private def box27516_3_gram26_run0 : Option (Grid 12) := box27516_3_gram26_run0Rows.map Grid.ofRows
private theorem box27516_3_gram26_run0_eq : (box27516_3_gram24_right.bind (run row27516Orientation.signs 13 0x87a5859187417590719075a88593819370627691539150919031)) = box27516_3_gram26_run0 := by decide +kernel

private theorem box27516_3_gram26_run : box27516_3_gram24_right.bind (run row27516Orientation.signs 13 0x87a5859187417590719075a88593819370627691539150919031) = box27516_3_gram26_run0 :=
  box27516_3_gram26_run0_eq

def box27516_3_gram26 : Tree 12 := .close 13 0x87a5859187417590719075a88593819370627691539150919031
private theorem box27516_3_gram26_checked : box27516_3_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram26_run (by decide +kernel)

def box27516_3_gram24 : Tree 12 := .split 0 0x0 1 9 (67359591407578) box27516_3_gram25 box27516_3_gram26
private theorem box27516_3_gram24_checked : box27516_3_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram24_run box27516_3_gram24_left_eq box27516_3_gram24_right_eq box27516_3_gram25_checked box27516_3_gram26_checked

private def box27516_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram23_right.bind (run row27516Orientation.signs 11 0x938787a573958593534175905490735075a885935091))).map Grid.toRows)
private def box27516_3_gram27_run0 : Option (Grid 12) := box27516_3_gram27_run0Rows.map Grid.ofRows
private theorem box27516_3_gram27_run0_eq : (box27516_3_gram23_right.bind (run row27516Orientation.signs 11 0x938787a573958593534175905490735075a885935091)) = box27516_3_gram27_run0 := by decide +kernel

private theorem box27516_3_gram27_run : box27516_3_gram23_right.bind (run row27516Orientation.signs 11 0x938787a573958593534175905490735075a885935091) = box27516_3_gram27_run0 :=
  box27516_3_gram27_run0_eq

def box27516_3_gram27 : Tree 12 := .close 11 0x938787a573958593534175905490735075a885935091
private theorem box27516_3_gram27_checked : box27516_3_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram27_run (by decide +kernel)

def box27516_3_gram23 : Tree 12 := .split 19 0x7341506187417190706276918491719060948193706276919031403160949184849143919641 5 9 (-81742687138230) box27516_3_gram24 box27516_3_gram27
private theorem box27516_3_gram23_checked : box27516_3_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram23_run box27516_3_gram23_left_eq box27516_3_gram23_right_eq box27516_3_gram24_checked box27516_3_gram27_checked

private theorem box27516_3_gram28_run : box27516_3_gram22_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram22_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram22_right

private def box27516_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram22_right 0 0 5 9 (-81742687138230) false).map Grid.toRows)
private def box27516_3_gram28_left : Option (Grid 12) := box27516_3_gram28_leftRows.map Grid.ofRows
private theorem box27516_3_gram28_left_eq : splitChild? row27516Orientation.signs box27516_3_gram22_right 0 0 5 9 (-81742687138230) false = box27516_3_gram28_left := by decide +kernel

private def box27516_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram22_right 0 0 5 9 (-81742687138230) true).map Grid.toRows)
private def box27516_3_gram28_right : Option (Grid 12) := box27516_3_gram28_rightRows.map Grid.ofRows
private theorem box27516_3_gram28_right_eq : splitChild? row27516Orientation.signs box27516_3_gram22_right 0 0 5 9 (-81742687138230) true = box27516_3_gram28_right := by decide +kernel

private def box27516_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram28_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_3_gram29_run0 : Option (Grid 12) := box27516_3_gram29_run0Rows.map Grid.ofRows
private theorem box27516_3_gram29_run0_eq : (box27516_3_gram28_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_3_gram29_run0 := by decide +kernel

private theorem box27516_3_gram29_run : box27516_3_gram28_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_3_gram29_run0 :=
  box27516_3_gram29_run0_eq

private def box27516_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram29_run0 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27516_3_gram29_left : Option (Grid 12) := box27516_3_gram29_leftRows.map Grid.ofRows
private theorem box27516_3_gram29_left_eq : splitChild? row27516Orientation.signs box27516_3_gram29_run0 0 0 1 9 (106424593550882) false = box27516_3_gram29_left := by decide +kernel

private def box27516_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram29_run0 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27516_3_gram29_right : Option (Grid 12) := box27516_3_gram29_rightRows.map Grid.ofRows
private theorem box27516_3_gram29_right_eq : splitChild? row27516Orientation.signs box27516_3_gram29_run0 0 0 1 9 (106424593550882) true = box27516_3_gram29_right := by decide +kernel

private def box27516_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram29_left.bind (run row27516Orientation.signs 22 0x8741734171907062769171906094706276918491809140316394719460948193a08343918091509196419031))).map Grid.toRows)
private def box27516_3_gram30_run0 : Option (Grid 12) := box27516_3_gram30_run0Rows.map Grid.ofRows
private theorem box27516_3_gram30_run0_eq : (box27516_3_gram29_left.bind (run row27516Orientation.signs 22 0x8741734171907062769171906094706276918491809140316394719460948193a08343918091509196419031)) = box27516_3_gram30_run0 := by decide +kernel

private theorem box27516_3_gram30_run : box27516_3_gram29_left.bind (run row27516Orientation.signs 22 0x8741734171907062769171906094706276918491809140316394719460948193a08343918091509196419031) = box27516_3_gram30_run0 :=
  box27516_3_gram30_run0_eq

private def box27516_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram30_run0 0 0 5 9 (-92561757468495) false).map Grid.toRows)
private def box27516_3_gram30_left : Option (Grid 12) := box27516_3_gram30_leftRows.map Grid.ofRows
private theorem box27516_3_gram30_left_eq : splitChild? row27516Orientation.signs box27516_3_gram30_run0 0 0 5 9 (-92561757468495) false = box27516_3_gram30_left := by decide +kernel

private def box27516_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram30_run0 0 0 5 9 (-92561757468495) true).map Grid.toRows)
private def box27516_3_gram30_right : Option (Grid 12) := box27516_3_gram30_rightRows.map Grid.ofRows
private theorem box27516_3_gram30_right_eq : splitChild? row27516Orientation.signs box27516_3_gram30_run0 0 0 5 9 (-92561757468495) true = box27516_3_gram30_right := by decide +kernel

private def box27516_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram30_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_3_gram31_run0 : Option (Grid 12) := box27516_3_gram31_run0Rows.map Grid.ofRows
private theorem box27516_3_gram31_run0_eq : (box27516_3_gram30_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_3_gram31_run0 := by decide +kernel

private theorem box27516_3_gram31_run : box27516_3_gram30_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_3_gram31_run0 :=
  box27516_3_gram31_run0_eq

private def box27516_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram31_run0 0 0 1 9 (96540490229346) false).map Grid.toRows)
private def box27516_3_gram31_left : Option (Grid 12) := box27516_3_gram31_leftRows.map Grid.ofRows
private theorem box27516_3_gram31_left_eq : splitChild? row27516Orientation.signs box27516_3_gram31_run0 0 0 1 9 (96540490229346) false = box27516_3_gram31_left := by decide +kernel

private def box27516_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram31_run0 0 0 1 9 (96540490229346) true).map Grid.toRows)
private def box27516_3_gram31_right : Option (Grid 12) := box27516_3_gram31_rightRows.map Grid.ofRows
private theorem box27516_3_gram31_right_eq : splitChild? row27516Orientation.signs box27516_3_gram31_run0 0 0 1 9 (96540490229346) true = box27516_3_gram31_right := by decide +kernel

private def box27516_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585938591539150919031))).map Grid.toRows)
private def box27516_3_gram32_run0 : Option (Grid 12) := box27516_3_gram32_run0Rows.map Grid.ofRows
private theorem box27516_3_gram32_run0_eq : (box27516_3_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585938591539150919031)) = box27516_3_gram32_run0 := by decide +kernel

private theorem box27516_3_gram32_run : box27516_3_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585938591539150919031) = box27516_3_gram32_run0 :=
  box27516_3_gram32_run0_eq

def box27516_3_gram32 : Tree 12 := .close 9 0x80a7a097a095a98585938591539150919031
private theorem box27516_3_gram32_checked : box27516_3_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram32_run (by decide +kernel)

private def box27516_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram31_right.bind (run row27516Orientation.signs 26 0x539885a787a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391409190317190))).map Grid.toRows)
private def box27516_3_gram33_run0 : Option (Grid 12) := box27516_3_gram33_run0Rows.map Grid.ofRows
private theorem box27516_3_gram33_run0_eq : (box27516_3_gram31_right.bind (run row27516Orientation.signs 26 0x539885a787a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391409190317190)) = box27516_3_gram33_run0 := by decide +kernel

private theorem box27516_3_gram33_run : box27516_3_gram31_right.bind (run row27516Orientation.signs 26 0x539885a787a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391409190317190) = box27516_3_gram33_run0 :=
  box27516_3_gram33_run0_eq

def box27516_3_gram33 : Tree 12 := .close 26 0x539885a787a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391409190317190
private theorem box27516_3_gram33_checked : box27516_3_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram33_run (by decide +kernel)

def box27516_3_gram31 : Tree 12 := .split 1 0x8593 1 9 (96540490229346) box27516_3_gram32 box27516_3_gram33
private theorem box27516_3_gram31_checked : box27516_3_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram31_run box27516_3_gram31_left_eq box27516_3_gram31_right_eq box27516_3_gram32_checked box27516_3_gram33_checked

private def box27516_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram30_right.bind (run row27516Orientation.signs 30 0x706476b3b7a3b763ba53b75363726072b76270627691759071903270762070a8a3987395a0955091b2615031a97075a8b395a095a985859385915391))).map Grid.toRows)
private def box27516_3_gram34_run0 : Option (Grid 12) := box27516_3_gram34_run0Rows.map Grid.ofRows
private theorem box27516_3_gram34_run0_eq : (box27516_3_gram30_right.bind (run row27516Orientation.signs 30 0x706476b3b7a3b763ba53b75363726072b76270627691759071903270762070a8a3987395a0955091b2615031a97075a8b395a095a985859385915391)) = box27516_3_gram34_run0 := by decide +kernel

private theorem box27516_3_gram34_run : box27516_3_gram30_right.bind (run row27516Orientation.signs 30 0x706476b3b7a3b763ba53b75363726072b76270627691759071903270762070a8a3987395a0955091b2615031a97075a8b395a095a985859385915391) = box27516_3_gram34_run0 :=
  box27516_3_gram34_run0_eq

def box27516_3_gram34 : Tree 12 := .close 30 0x706476b3b7a3b763ba53b75363726072b76270627691759071903270762070a8a3987395a0955091b2615031a97075a8b395a095a985859385915391
private theorem box27516_3_gram34_checked : box27516_3_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram34_run (by decide +kernel)

def box27516_3_gram30 : Tree 12 := .split 22 0x8741734171907062769171906094706276918491809140316394719460948193a08343918091509196419031 5 9 (-92561757468495) box27516_3_gram31 box27516_3_gram34
private theorem box27516_3_gram30_checked : box27516_3_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram30_run box27516_3_gram30_left_eq box27516_3_gram30_right_eq box27516_3_gram31_checked box27516_3_gram34_checked

private def box27516_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram29_right.bind (run row27516Orientation.signs 9 0x60944031709484938193b09396b143919031))).map Grid.toRows)
private def box27516_3_gram35_run0 : Option (Grid 12) := box27516_3_gram35_run0Rows.map Grid.ofRows
private theorem box27516_3_gram35_run0_eq : (box27516_3_gram29_right.bind (run row27516Orientation.signs 9 0x60944031709484938193b09396b143919031)) = box27516_3_gram35_run0 := by decide +kernel

private theorem box27516_3_gram35_run : box27516_3_gram29_right.bind (run row27516Orientation.signs 9 0x60944031709484938193b09396b143919031) = box27516_3_gram35_run0 :=
  box27516_3_gram35_run0_eq

private def box27516_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram35_run0 0 0 5 9 (-92561757468495) false).map Grid.toRows)
private def box27516_3_gram35_left : Option (Grid 12) := box27516_3_gram35_leftRows.map Grid.ofRows
private theorem box27516_3_gram35_left_eq : splitChild? row27516Orientation.signs box27516_3_gram35_run0 0 0 5 9 (-92561757468495) false = box27516_3_gram35_left := by decide +kernel

private def box27516_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram35_run0 0 0 5 9 (-92561757468495) true).map Grid.toRows)
private def box27516_3_gram35_right : Option (Grid 12) := box27516_3_gram35_rightRows.map Grid.ofRows
private theorem box27516_3_gram35_right_eq : splitChild? row27516Orientation.signs box27516_3_gram35_run0 0 0 5 9 (-92561757468495) true = box27516_3_gram35_right := by decide +kernel

private def box27516_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967292312190321092b6b26192312190923032109274219097409230321092747062764242b6b210b095b094b481b895b195859350912160))).map Grid.toRows)
private def box27516_3_gram36_run0 : Option (Grid 12) := box27516_3_gram36_run0Rows.map Grid.ofRows
private theorem box27516_3_gram36_run0_eq : (box27516_3_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967292312190321092b6b26192312190923032109274219097409230321092747062764242b6b210b095b094b481b895b195859350912160)) = box27516_3_gram36_run0 := by decide +kernel

private theorem box27516_3_gram36_run : box27516_3_gram35_left.bind (run row27516Orientation.signs 30 0x61206094967292312190321092b6b26192312190923032109274219097409230321092747062764242b6b210b095b094b481b895b195859350912160) = box27516_3_gram36_run0 :=
  box27516_3_gram36_run0_eq

def box27516_3_gram36 : Tree 12 := .close 30 0x61206094967292312190321092b6b26192312190923032109274219097409230321092747062764242b6b210b095b094b481b895b195859350912160
private theorem box27516_3_gram36_checked : box27516_3_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram36_run (by decide +kernel)

private def box27516_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram35_right.bind (run row27516Orientation.signs 2 0x85932160))).map Grid.toRows)
private def box27516_3_gram37_run0 : Option (Grid 12) := box27516_3_gram37_run0Rows.map Grid.ofRows
private theorem box27516_3_gram37_run0_eq : (box27516_3_gram35_right.bind (run row27516Orientation.signs 2 0x85932160)) = box27516_3_gram37_run0 := by decide +kernel

private theorem box27516_3_gram37_run : box27516_3_gram35_right.bind (run row27516Orientation.signs 2 0x85932160) = box27516_3_gram37_run0 :=
  box27516_3_gram37_run0_eq

private def box27516_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram37_run0 0 0 1 9 (116308696872418) false).map Grid.toRows)
private def box27516_3_gram37_left : Option (Grid 12) := box27516_3_gram37_leftRows.map Grid.ofRows
private theorem box27516_3_gram37_left_eq : splitChild? row27516Orientation.signs box27516_3_gram37_run0 0 0 1 9 (116308696872418) false = box27516_3_gram37_left := by decide +kernel

private def box27516_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram37_run0 0 0 1 9 (116308696872418) true).map Grid.toRows)
private def box27516_3_gram37_right : Option (Grid 12) := box27516_3_gram37_rightRows.map Grid.ofRows
private theorem box27516_3_gram37_right_eq : splitChild? row27516Orientation.signs box27516_3_gram37_run0 0 0 1 9 (116308696872418) true = box27516_3_gram37_right := by decide +kernel

private def box27516_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram37_left.bind (run row27516Orientation.signs 24 0x87a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391874190317190))).map Grid.toRows)
private def box27516_3_gram38_run0 : Option (Grid 12) := box27516_3_gram38_run0Rows.map Grid.ofRows
private theorem box27516_3_gram38_run0_eq : (box27516_3_gram37_left.bind (run row27516Orientation.signs 24 0x87a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391874190317190)) = box27516_3_gram38_run0 := by decide +kernel

private theorem box27516_3_gram38_run : box27516_3_gram37_left.bind (run row27516Orientation.signs 24 0x87a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391874190317190) = box27516_3_gram38_run0 :=
  box27516_3_gram38_run0_eq

def box27516_3_gram38 : Tree 12 := .close 24 0x87a5874175907190974075a885a7706276918741403175907190974075a8609484938193706276914391874190317190
private theorem box27516_3_gram38_checked : box27516_3_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram38_run (by decide +kernel)

private def box27516_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram37_right.bind (run row27516Orientation.signs 22 0x312032b621b6b395639432b1b2615341216061206310b210b195b095b0946094b45396b15491439150919031))).map Grid.toRows)
private def box27516_3_gram39_run0 : Option (Grid 12) := box27516_3_gram39_run0Rows.map Grid.ofRows
private theorem box27516_3_gram39_run0_eq : (box27516_3_gram37_right.bind (run row27516Orientation.signs 22 0x312032b621b6b395639432b1b2615341216061206310b210b195b095b0946094b45396b15491439150919031)) = box27516_3_gram39_run0 := by decide +kernel

private theorem box27516_3_gram39_run : box27516_3_gram37_right.bind (run row27516Orientation.signs 22 0x312032b621b6b395639432b1b2615341216061206310b210b195b095b0946094b45396b15491439150919031) = box27516_3_gram39_run0 :=
  box27516_3_gram39_run0_eq

def box27516_3_gram39 : Tree 12 := .close 22 0x312032b621b6b395639432b1b2615341216061206310b210b195b095b0946094b45396b15491439150919031
private theorem box27516_3_gram39_checked : box27516_3_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram39_run (by decide +kernel)

def box27516_3_gram37 : Tree 12 := .split 2 0x85932160 1 9 (116308696872418) box27516_3_gram38 box27516_3_gram39
private theorem box27516_3_gram37_checked : box27516_3_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram37_run box27516_3_gram37_left_eq box27516_3_gram37_right_eq box27516_3_gram38_checked box27516_3_gram39_checked

def box27516_3_gram35 : Tree 12 := .split 9 0x60944031709484938193b09396b143919031 5 9 (-92561757468495) box27516_3_gram36 box27516_3_gram37
private theorem box27516_3_gram35_checked : box27516_3_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram35_run box27516_3_gram35_left_eq box27516_3_gram35_right_eq box27516_3_gram36_checked box27516_3_gram37_checked

def box27516_3_gram29 : Tree 12 := .split 1 0x8593 1 9 (106424593550882) box27516_3_gram30 box27516_3_gram35
private theorem box27516_3_gram29_checked : box27516_3_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram29_run box27516_3_gram29_left_eq box27516_3_gram29_right_eq box27516_3_gram30_checked box27516_3_gram35_checked

private theorem box27516_3_gram40_run : box27516_3_gram28_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram28_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram28_right

private def box27516_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram28_right 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27516_3_gram40_left : Option (Grid 12) := box27516_3_gram40_leftRows.map Grid.ofRows
private theorem box27516_3_gram40_left_eq : splitChild? row27516Orientation.signs box27516_3_gram28_right 0 0 1 9 (106424593550882) false = box27516_3_gram40_left := by decide +kernel

private def box27516_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram28_right 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27516_3_gram40_right : Option (Grid 12) := box27516_3_gram40_rightRows.map Grid.ofRows
private theorem box27516_3_gram40_right_eq : splitChild? row27516Orientation.signs box27516_3_gram28_right 0 0 1 9 (106424593550882) true = box27516_3_gram40_right := by decide +kernel

private def box27516_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram40_left.bind (run row27516Orientation.signs 15 0x75a885a787a5874185417590549071948193706276916091509196419031))).map Grid.toRows)
private def box27516_3_gram41_run0 : Option (Grid 12) := box27516_3_gram41_run0Rows.map Grid.ofRows
private theorem box27516_3_gram41_run0_eq : (box27516_3_gram40_left.bind (run row27516Orientation.signs 15 0x75a885a787a5874185417590549071948193706276916091509196419031)) = box27516_3_gram41_run0 := by decide +kernel

private theorem box27516_3_gram41_run : box27516_3_gram40_left.bind (run row27516Orientation.signs 15 0x75a885a787a5874185417590549071948193706276916091509196419031) = box27516_3_gram41_run0 :=
  box27516_3_gram41_run0_eq

def box27516_3_gram41 : Tree 12 := .close 15 0x75a885a787a5874185417590549071948193706276916091509196419031
private theorem box27516_3_gram41_checked : box27516_3_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram41_run (by decide +kernel)

private def box27516_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram40_right.bind (run row27516Orientation.signs 14 0x879070627640609480918741403184938193a08396b1439180919031))).map Grid.toRows)
private def box27516_3_gram42_run0 : Option (Grid 12) := box27516_3_gram42_run0Rows.map Grid.ofRows
private theorem box27516_3_gram42_run0_eq : (box27516_3_gram40_right.bind (run row27516Orientation.signs 14 0x879070627640609480918741403184938193a08396b1439180919031)) = box27516_3_gram42_run0 := by decide +kernel

private theorem box27516_3_gram42_run : box27516_3_gram40_right.bind (run row27516Orientation.signs 14 0x879070627640609480918741403184938193a08396b1439180919031) = box27516_3_gram42_run0 :=
  box27516_3_gram42_run0_eq

private def box27516_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram42_run0 0 0 5 9 (-70923616807966) false).map Grid.toRows)
private def box27516_3_gram42_left : Option (Grid 12) := box27516_3_gram42_leftRows.map Grid.ofRows
private theorem box27516_3_gram42_left_eq : splitChild? row27516Orientation.signs box27516_3_gram42_run0 0 0 5 9 (-70923616807966) false = box27516_3_gram42_left := by decide +kernel

private def box27516_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram42_run0 0 0 5 9 (-70923616807966) true).map Grid.toRows)
private def box27516_3_gram42_right : Option (Grid 12) := box27516_3_gram42_rightRows.map Grid.ofRows
private theorem box27516_3_gram42_right_eq : splitChild? row27516Orientation.signs box27516_3_gram42_run0 0 0 5 9 (-70923616807966) true = box27516_3_gram42_right := by decide +kernel

private def box27516_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram42_left.bind (run row27516Orientation.signs 5 0x321065b9b89585932160))).map Grid.toRows)
private def box27516_3_gram43_run0 : Option (Grid 12) := box27516_3_gram43_run0Rows.map Grid.ofRows
private theorem box27516_3_gram43_run0_eq : (box27516_3_gram42_left.bind (run row27516Orientation.signs 5 0x321065b9b89585932160)) = box27516_3_gram43_run0 := by decide +kernel

private theorem box27516_3_gram43_run : box27516_3_gram42_left.bind (run row27516Orientation.signs 5 0x321065b9b89585932160) = box27516_3_gram43_run0 :=
  box27516_3_gram43_run0_eq

private def box27516_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram43_run0 0 0 1 9 (116308696872418) false).map Grid.toRows)
private def box27516_3_gram43_left : Option (Grid 12) := box27516_3_gram43_leftRows.map Grid.ofRows
private theorem box27516_3_gram43_left_eq : splitChild? row27516Orientation.signs box27516_3_gram43_run0 0 0 1 9 (116308696872418) false = box27516_3_gram43_left := by decide +kernel

private def box27516_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram43_run0 0 0 1 9 (116308696872418) true).map Grid.toRows)
private def box27516_3_gram43_right : Option (Grid 12) := box27516_3_gram43_rightRows.map Grid.ofRows
private theorem box27516_3_gram43_right_eq : splitChild? row27516Orientation.signs box27516_3_gram43_run0 0 0 1 9 (116308696872418) true = box27516_3_gram43_right := by decide +kernel

private def box27516_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram43_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593706276915391509190317190))).map Grid.toRows)
private def box27516_3_gram44_run0 : Option (Grid 12) := box27516_3_gram44_run0Rows.map Grid.ofRows
private theorem box27516_3_gram44_run0_eq : (box27516_3_gram43_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593706276915391509190317190)) = box27516_3_gram44_run0 := by decide +kernel

private theorem box27516_3_gram44_run : box27516_3_gram43_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593706276915391509190317190) = box27516_3_gram44_run0 :=
  box27516_3_gram44_run0_eq

def box27516_3_gram44 : Tree 12 := .close 11 0x80a7a097a095a9858593706276915391509190317190
private theorem box27516_3_gram44_checked : box27516_3_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram44_run (by decide +kernel)

private def box27516_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram43_right.bind (run row27516Orientation.signs 32 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091b2618741964140317590719021808270974087409230823061206310521086b975a8b098b1956394609484938193b093706296b1769143918091509190317190))).map Grid.toRows)
private def box27516_3_gram45_run0 : Option (Grid 12) := box27516_3_gram45_run0Rows.map Grid.ofRows
private theorem box27516_3_gram45_run0_eq : (box27516_3_gram43_right.bind (run row27516Orientation.signs 32 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091b2618741964140317590719021808270974087409230823061206310521086b975a8b098b1956394609484938193b093706296b1769143918091509190317190)) = box27516_3_gram45_run0 := by decide +kernel

private def box27516_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram45_run0.bind (run row27516Orientation.signs 24 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091))).map Grid.toRows)
private def box27516_3_gram45_run32 : Option (Grid 12) := box27516_3_gram45_run32Rows.map Grid.ofRows
private theorem box27516_3_gram45_run32_eq : (box27516_3_gram45_run0.bind (run row27516Orientation.signs 24 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091)) = box27516_3_gram45_run32 := by decide +kernel

private theorem box27516_3_gram45_run : box27516_3_gram43_right.bind (run row27516Orientation.signs 56 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091b2618741964140317590719021808270974087409230823061206310521086b975a8b098b1956394609484938193b093706296b1769143918091509190317190) = box27516_3_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 24 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091b2618741964140317590719021808270974087409230823061206310521086b975a8b098b1956394609484938193b093706296b1769143918091509190317190 box27516_3_gram45_run0_eq (box27516_3_gram45_run32_eq)

def box27516_3_gram45 : Tree 12 := .close 56 0x927552b39281b26182615261923175902180974082306120b210321075a885a7b095609465b3706282b1869176918091b2618741964140317590719021808270974087409230823061206310521086b975a8b098b1956394609484938193b093706296b1769143918091509190317190
private theorem box27516_3_gram45_checked : box27516_3_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram45_run (by decide +kernel)

def box27516_3_gram43 : Tree 12 := .split 5 0x321065b9b89585932160 1 9 (116308696872418) box27516_3_gram44 box27516_3_gram45
private theorem box27516_3_gram43_checked : box27516_3_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram43_run box27516_3_gram43_left_eq box27516_3_gram43_right_eq box27516_3_gram44_checked box27516_3_gram45_checked

private def box27516_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram42_right.bind (run row27516Orientation.signs 15 0x408787a570627691854175905490719075a870a8a095a985859353915091))).map Grid.toRows)
private def box27516_3_gram46_run0 : Option (Grid 12) := box27516_3_gram46_run0Rows.map Grid.ofRows
private theorem box27516_3_gram46_run0_eq : (box27516_3_gram42_right.bind (run row27516Orientation.signs 15 0x408787a570627691854175905490719075a870a8a095a985859353915091)) = box27516_3_gram46_run0 := by decide +kernel

private theorem box27516_3_gram46_run : box27516_3_gram42_right.bind (run row27516Orientation.signs 15 0x408787a570627691854175905490719075a870a8a095a985859353915091) = box27516_3_gram46_run0 :=
  box27516_3_gram46_run0_eq

def box27516_3_gram46 : Tree 12 := .close 15 0x408787a570627691854175905490719075a870a8a095a985859353915091
private theorem box27516_3_gram46_checked : box27516_3_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram46_run (by decide +kernel)

def box27516_3_gram42 : Tree 12 := .split 14 0x879070627640609480918741403184938193a08396b1439180919031 5 9 (-70923616807966) box27516_3_gram43 box27516_3_gram46
private theorem box27516_3_gram42_checked : box27516_3_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram42_run box27516_3_gram42_left_eq box27516_3_gram42_right_eq box27516_3_gram43_checked box27516_3_gram46_checked

def box27516_3_gram40 : Tree 12 := .split 0 0x0 1 9 (106424593550882) box27516_3_gram41 box27516_3_gram42
private theorem box27516_3_gram40_checked : box27516_3_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram40_run box27516_3_gram40_left_eq box27516_3_gram40_right_eq box27516_3_gram41_checked box27516_3_gram42_checked

def box27516_3_gram28 : Tree 12 := .split 0 0x0 5 9 (-81742687138230) box27516_3_gram29 box27516_3_gram40
private theorem box27516_3_gram28_checked : box27516_3_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram28_run box27516_3_gram28_left_eq box27516_3_gram28_right_eq box27516_3_gram29_checked box27516_3_gram40_checked

def box27516_3_gram22 : Tree 12 := .split 1 0x8593 1 9 (86656386907810) box27516_3_gram23 box27516_3_gram28
private theorem box27516_3_gram22_checked : box27516_3_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram22_run box27516_3_gram22_left_eq box27516_3_gram22_right_eq box27516_3_gram23_checked box27516_3_gram28_checked

private theorem box27516_3_gram47_run : box27516_3_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram21_right

private def box27516_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram21_right 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27516_3_gram47_left : Option (Grid 12) := box27516_3_gram47_leftRows.map Grid.ofRows
private theorem box27516_3_gram47_left_eq : splitChild? row27516Orientation.signs box27516_3_gram21_right 0 0 1 9 (86656386907810) false = box27516_3_gram47_left := by decide +kernel

private def box27516_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram21_right 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27516_3_gram47_right : Option (Grid 12) := box27516_3_gram47_rightRows.map Grid.ofRows
private theorem box27516_3_gram47_right_eq : splitChild? row27516Orientation.signs box27516_3_gram21_right 0 0 1 9 (86656386907810) true = box27516_3_gram47_right := by decide +kernel

private def box27516_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram47_left.bind (run row27516Orientation.signs 17 0x906565b3905365916391506196516051651063946094659143915091409196419031))).map Grid.toRows)
private def box27516_3_gram48_run0 : Option (Grid 12) := box27516_3_gram48_run0Rows.map Grid.ofRows
private theorem box27516_3_gram48_run0_eq : (box27516_3_gram47_left.bind (run row27516Orientation.signs 17 0x906565b3905365916391506196516051651063946094659143915091409196419031)) = box27516_3_gram48_run0 := by decide +kernel

private theorem box27516_3_gram48_run : box27516_3_gram47_left.bind (run row27516Orientation.signs 17 0x906565b3905365916391506196516051651063946094659143915091409196419031) = box27516_3_gram48_run0 :=
  box27516_3_gram48_run0_eq

def box27516_3_gram48 : Tree 12 := .close 17 0x906565b3905365916391506196516051651063946094659143915091409196419031
private theorem box27516_3_gram48_checked : box27516_3_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram48_run (by decide +kernel)

private def box27516_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram47_right.bind (run row27516Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box27516_3_gram49_run0 : Option (Grid 12) := box27516_3_gram49_run0Rows.map Grid.ofRows
private theorem box27516_3_gram49_run0_eq : (box27516_3_gram47_right.bind (run row27516Orientation.signs 3 0x403143919031)) = box27516_3_gram49_run0 := by decide +kernel

private theorem box27516_3_gram49_run : box27516_3_gram47_right.bind (run row27516Orientation.signs 3 0x403143919031) = box27516_3_gram49_run0 :=
  box27516_3_gram49_run0_eq

private def box27516_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram49_run0 0 0 5 9 (-38466405817172) false).map Grid.toRows)
private def box27516_3_gram49_left : Option (Grid 12) := box27516_3_gram49_leftRows.map Grid.ofRows
private theorem box27516_3_gram49_left_eq : splitChild? row27516Orientation.signs box27516_3_gram49_run0 0 0 5 9 (-38466405817172) false = box27516_3_gram49_left := by decide +kernel

private def box27516_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram49_run0 0 0 5 9 (-38466405817172) true).map Grid.toRows)
private def box27516_3_gram49_right : Option (Grid 12) := box27516_3_gram49_rightRows.map Grid.ofRows
private theorem box27516_3_gram49_right_eq : splitChild? row27516Orientation.signs box27516_3_gram49_run0 0 0 5 9 (-38466405817172) true = box27516_3_gram49_right := by decide +kernel

private theorem box27516_3_gram50_run : box27516_3_gram49_left.bind (run row27516Orientation.signs 0 0x0) = box27516_3_gram49_left :=
  run_from_zero row27516Orientation.signs 0 box27516_3_gram49_left

private def box27516_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram49_left 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27516_3_gram50_left : Option (Grid 12) := box27516_3_gram50_leftRows.map Grid.ofRows
private theorem box27516_3_gram50_left_eq : splitChild? row27516Orientation.signs box27516_3_gram49_left 0 0 1 9 (106424593550882) false = box27516_3_gram50_left := by decide +kernel

private def box27516_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram49_left 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27516_3_gram50_right : Option (Grid 12) := box27516_3_gram50_rightRows.map Grid.ofRows
private theorem box27516_3_gram50_right_eq : splitChild? row27516Orientation.signs box27516_3_gram49_left 0 0 1 9 (106424593550882) true = box27516_3_gram50_right := by decide +kernel

private def box27516_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram50_left.bind (run row27516Orientation.signs 22 0x908797a587a5a985706276918091874185417590549071907095719460948193706276916091509196419031))).map Grid.toRows)
private def box27516_3_gram51_run0 : Option (Grid 12) := box27516_3_gram51_run0Rows.map Grid.ofRows
private theorem box27516_3_gram51_run0_eq : (box27516_3_gram50_left.bind (run row27516Orientation.signs 22 0x908797a587a5a985706276918091874185417590549071907095719460948193706276916091509196419031)) = box27516_3_gram51_run0 := by decide +kernel

private theorem box27516_3_gram51_run : box27516_3_gram50_left.bind (run row27516Orientation.signs 22 0x908797a587a5a985706276918091874185417590549071907095719460948193706276916091509196419031) = box27516_3_gram51_run0 :=
  box27516_3_gram51_run0_eq

def box27516_3_gram51 : Tree 12 := .close 22 0x908797a587a5a985706276918091874185417590549071907095719460948193706276916091509196419031
private theorem box27516_3_gram51_checked : box27516_3_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram51_run (by decide +kernel)

private def box27516_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram50_right.bind (run row27516Orientation.signs 32 0x7062765165416021719021607620612075a870a887a5a095a9856094965485935491809187418541754153414031549084938193a0835491439180917091509140919031))).map Grid.toRows)
private def box27516_3_gram52_run0 : Option (Grid 12) := box27516_3_gram52_run0Rows.map Grid.ofRows
private theorem box27516_3_gram52_run0_eq : (box27516_3_gram50_right.bind (run row27516Orientation.signs 32 0x7062765165416021719021607620612075a870a887a5a095a9856094965485935491809187418541754153414031549084938193a0835491439180917091509140919031)) = box27516_3_gram52_run0 := by decide +kernel

private def box27516_3_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram52_run0.bind (run row27516Orientation.signs 2 0x70627651))).map Grid.toRows)
private def box27516_3_gram52_run32 : Option (Grid 12) := box27516_3_gram52_run32Rows.map Grid.ofRows
private theorem box27516_3_gram52_run32_eq : (box27516_3_gram52_run0.bind (run row27516Orientation.signs 2 0x70627651)) = box27516_3_gram52_run32 := by decide +kernel

private theorem box27516_3_gram52_run : box27516_3_gram50_right.bind (run row27516Orientation.signs 34 0x7062765165416021719021607620612075a870a887a5a095a9856094965485935491809187418541754153414031549084938193a0835491439180917091509140919031) = box27516_3_gram52_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x7062765165416021719021607620612075a870a887a5a095a9856094965485935491809187418541754153414031549084938193a0835491439180917091509140919031 box27516_3_gram52_run0_eq (box27516_3_gram52_run32_eq)

def box27516_3_gram52 : Tree 12 := .close 34 0x7062765165416021719021607620612075a870a887a5a095a9856094965485935491809187418541754153414031549084938193a0835491439180917091509140919031
private theorem box27516_3_gram52_checked : box27516_3_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram52_run (by decide +kernel)

def box27516_3_gram50 : Tree 12 := .split 0 0x0 1 9 (106424593550882) box27516_3_gram51 box27516_3_gram52
private theorem box27516_3_gram50_checked : box27516_3_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram50_run box27516_3_gram50_left_eq box27516_3_gram50_right_eq box27516_3_gram51_checked box27516_3_gram52_checked

private def box27516_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram49_right.bind (run row27516Orientation.signs 14 0x65306510639563946094965490536051654153415031549053b95091))).map Grid.toRows)
private def box27516_3_gram53_run0 : Option (Grid 12) := box27516_3_gram53_run0Rows.map Grid.ofRows
private theorem box27516_3_gram53_run0_eq : (box27516_3_gram49_right.bind (run row27516Orientation.signs 14 0x65306510639563946094965490536051654153415031549053b95091)) = box27516_3_gram53_run0 := by decide +kernel

private theorem box27516_3_gram53_run : box27516_3_gram49_right.bind (run row27516Orientation.signs 14 0x65306510639563946094965490536051654153415031549053b95091) = box27516_3_gram53_run0 :=
  box27516_3_gram53_run0_eq

def box27516_3_gram53 : Tree 12 := .close 14 0x65306510639563946094965490536051654153415031549053b95091
private theorem box27516_3_gram53_checked : box27516_3_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram53_run (by decide +kernel)

def box27516_3_gram49 : Tree 12 := .split 3 0x403143919031 5 9 (-38466405817172) box27516_3_gram50 box27516_3_gram53
private theorem box27516_3_gram49_checked : box27516_3_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram49_run box27516_3_gram49_left_eq box27516_3_gram49_right_eq box27516_3_gram50_checked box27516_3_gram53_checked

def box27516_3_gram47 : Tree 12 := .split 0 0x0 1 9 (86656386907810) box27516_3_gram48 box27516_3_gram49
private theorem box27516_3_gram47_checked : box27516_3_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram47_run box27516_3_gram47_left_eq box27516_3_gram47_right_eq box27516_3_gram48_checked box27516_3_gram49_checked

def box27516_3_gram21 : Tree 12 := .split 1 0x7194 5 9 (-60104546477701) box27516_3_gram22 box27516_3_gram47
private theorem box27516_3_gram21_checked : box27516_3_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram21_run box27516_3_gram21_left_eq box27516_3_gram21_right_eq box27516_3_gram22_checked box27516_3_gram47_checked

private def box27516_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_3_gram54_run0 : Option (Grid 12) := box27516_3_gram54_run0Rows.map Grid.ofRows
private theorem box27516_3_gram54_run0_eq : (box27516_3_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_3_gram54_run0 := by decide +kernel

private theorem box27516_3_gram54_run : box27516_3_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_3_gram54_run0 :=
  box27516_3_gram54_run0_eq

private def box27516_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram54_run0 0 0 5 9 (-60104546477701) false).map Grid.toRows)
private def box27516_3_gram54_left : Option (Grid 12) := box27516_3_gram54_leftRows.map Grid.ofRows
private theorem box27516_3_gram54_left_eq : splitChild? row27516Orientation.signs box27516_3_gram54_run0 0 0 5 9 (-60104546477701) false = box27516_3_gram54_left := by decide +kernel

private def box27516_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram54_run0 0 0 5 9 (-60104546477701) true).map Grid.toRows)
private def box27516_3_gram54_right : Option (Grid 12) := box27516_3_gram54_rightRows.map Grid.ofRows
private theorem box27516_3_gram54_right_eq : splitChild? row27516Orientation.signs box27516_3_gram54_run0 0 0 5 9 (-60104546477701) true = box27516_3_gram54_right := by decide +kernel

private def box27516_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram54_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_3_gram55_run0 : Option (Grid 12) := box27516_3_gram55_run0Rows.map Grid.ofRows
private theorem box27516_3_gram55_run0_eq : (box27516_3_gram54_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_3_gram55_run0 := by decide +kernel

private theorem box27516_3_gram55_run : box27516_3_gram54_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_3_gram55_run0 :=
  box27516_3_gram55_run0_eq

private def box27516_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram55_run0 0 0 1 9 (153621664103330) false).map Grid.toRows)
private def box27516_3_gram55_left : Option (Grid 12) := box27516_3_gram55_leftRows.map Grid.ofRows
private theorem box27516_3_gram55_left_eq : splitChild? row27516Orientation.signs box27516_3_gram55_run0 0 0 1 9 (153621664103330) false = box27516_3_gram55_left := by decide +kernel

private def box27516_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram55_run0 0 0 1 9 (153621664103330) true).map Grid.toRows)
private def box27516_3_gram55_right : Option (Grid 12) := box27516_3_gram55_rightRows.map Grid.ofRows
private theorem box27516_3_gram55_right_eq : splitChild? row27516Orientation.signs box27516_3_gram55_run0 0 0 1 9 (153621664103330) true = box27516_3_gram55_right := by decide +kernel

private def box27516_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram55_left.bind (run row27516Orientation.signs 24 0x82a773416021879071902160974070626021216076406120609440316021216060948043438140318193b09343919031))).map Grid.toRows)
private def box27516_3_gram56_run0 : Option (Grid 12) := box27516_3_gram56_run0Rows.map Grid.ofRows
private theorem box27516_3_gram56_run0_eq : (box27516_3_gram55_left.bind (run row27516Orientation.signs 24 0x82a773416021879071902160974070626021216076406120609440316021216060948043438140318193b09343919031)) = box27516_3_gram56_run0 := by decide +kernel

private theorem box27516_3_gram56_run : box27516_3_gram55_left.bind (run row27516Orientation.signs 24 0x82a773416021879071902160974070626021216076406120609440316021216060948043438140318193b09343919031) = box27516_3_gram56_run0 :=
  box27516_3_gram56_run0_eq

private def box27516_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram56_run0 0 0 5 9 (-81742687138230) false).map Grid.toRows)
private def box27516_3_gram56_left : Option (Grid 12) := box27516_3_gram56_leftRows.map Grid.ofRows
private theorem box27516_3_gram56_left_eq : splitChild? row27516Orientation.signs box27516_3_gram56_run0 0 0 5 9 (-81742687138230) false = box27516_3_gram56_left := by decide +kernel

private def box27516_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram56_run0 0 0 5 9 (-81742687138230) true).map Grid.toRows)
private def box27516_3_gram56_right : Option (Grid 12) := box27516_3_gram56_rightRows.map Grid.ofRows
private theorem box27516_3_gram56_right_eq : splitChild? row27516Orientation.signs box27516_3_gram56_run0 0 0 5 9 (-81742687138230) true = box27516_3_gram56_right := by decide +kernel

private def box27516_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram56_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram57_run0 : Option (Grid 12) := box27516_3_gram57_run0Rows.map Grid.ofRows
private theorem box27516_3_gram57_run0_eq : (box27516_3_gram56_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram57_run0 := by decide +kernel

private theorem box27516_3_gram57_run : box27516_3_gram56_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram57_run0 :=
  box27516_3_gram57_run0_eq

def box27516_3_gram57 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram57_checked : box27516_3_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram57_run (by decide +kernel)

private def box27516_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram56_right.bind (run row27516Orientation.signs 8 0x82b1b26121603210b195859360212160))).map Grid.toRows)
private def box27516_3_gram58_run0 : Option (Grid 12) := box27516_3_gram58_run0Rows.map Grid.ofRows
private theorem box27516_3_gram58_run0_eq : (box27516_3_gram56_right.bind (run row27516Orientation.signs 8 0x82b1b26121603210b195859360212160)) = box27516_3_gram58_run0 := by decide +kernel

private theorem box27516_3_gram58_run : box27516_3_gram56_right.bind (run row27516Orientation.signs 8 0x82b1b26121603210b195859360212160) = box27516_3_gram58_run0 :=
  box27516_3_gram58_run0_eq

private def box27516_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram58_run0 0 0 1 9 (139907232148642) false).map Grid.toRows)
private def box27516_3_gram58_left : Option (Grid 12) := box27516_3_gram58_leftRows.map Grid.ofRows
private theorem box27516_3_gram58_left_eq : splitChild? row27516Orientation.signs box27516_3_gram58_run0 0 0 1 9 (139907232148642) false = box27516_3_gram58_left := by decide +kernel

private def box27516_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram58_run0 0 0 1 9 (139907232148642) true).map Grid.toRows)
private def box27516_3_gram58_right : Option (Grid 12) := box27516_3_gram58_rightRows.map Grid.ofRows
private theorem box27516_3_gram58_right_eq : splitChild? row27516Orientation.signs box27516_3_gram58_run0 0 0 1 9 (139907232148642) true = box27516_3_gram58_right := by decide +kernel

private def box27516_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram58_left.bind (run row27516Orientation.signs 32 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b132b16391b261854153415431803140316021879075902180974076407340923082306120521075a8639460948493819380938043549143915091874190317190))).map Grid.toRows)
private def box27516_3_gram59_run0 : Option (Grid 12) := box27516_3_gram59_run0Rows.map Grid.ofRows
private theorem box27516_3_gram59_run0_eq : (box27516_3_gram58_left.bind (run row27516Orientation.signs 32 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b132b16391b261854153415431803140316021879075902180974076407340923082306120521075a8639460948493819380938043549143915091874190317190)) = box27516_3_gram59_run0 := by decide +kernel

private def box27516_3_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram59_run0.bind (run row27516Orientation.signs 32 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b1))).map Grid.toRows)
private def box27516_3_gram59_run32 : Option (Grid 12) := box27516_3_gram59_run32Rows.map Grid.ofRows
private theorem box27516_3_gram59_run32_eq : (box27516_3_gram59_run0.bind (run row27516Orientation.signs 32 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b1)) = box27516_3_gram59_run32 := by decide +kernel

private def box27516_3_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram59_run32.bind (run row27516Orientation.signs 3 0x427552b342b3))).map Grid.toRows)
private def box27516_3_gram59_run64 : Option (Grid 12) := box27516_3_gram59_run64Rows.map Grid.ofRows
private theorem box27516_3_gram59_run64_eq : (box27516_3_gram59_run32.bind (run row27516Orientation.signs 3 0x427552b342b3)) = box27516_3_gram59_run64 := by decide +kernel

private theorem box27516_3_gram59_run : box27516_3_gram58_left.bind (run row27516Orientation.signs 67 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b132b16391b261854153415431803140316021879075902180974076407340923082306120521075a8639460948493819380938043549143915091874190317190) = box27516_3_gram59_run64 :=
  run_from_eq row27516Orientation.signs 32 35 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b132b16391b261854153415431803140316021879075902180974076407340923082306120521075a8639460948493819380938043549143915091874190317190 box27516_3_gram59_run0_eq (run_from_eq row27516Orientation.signs 32 3 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b1 box27516_3_gram59_run32_eq (box27516_3_gram59_run64_eq))

def box27516_3_gram59 : Tree 12 := .close 67 0x427552b342b35273b463b26375926391b481926152614261326196319231632184907390218097407340823063206120321075a885a792b687a5609465b385936372706282b132b16391b261854153415431803140316021879075902180974076407340923082306120521075a8639460948493819380938043549143915091874190317190
private theorem box27516_3_gram59_checked : box27516_3_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram59_run (by decide +kernel)

private def box27516_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram58_right.bind (run row27516Orientation.signs 21 0xb062603263b132b1b261b06160212180823061206310b210b098b19560948093804396b1b89143919031))).map Grid.toRows)
private def box27516_3_gram60_run0 : Option (Grid 12) := box27516_3_gram60_run0Rows.map Grid.ofRows
private theorem box27516_3_gram60_run0_eq : (box27516_3_gram58_right.bind (run row27516Orientation.signs 21 0xb062603263b132b1b261b06160212180823061206310b210b098b19560948093804396b1b89143919031)) = box27516_3_gram60_run0 := by decide +kernel

private theorem box27516_3_gram60_run : box27516_3_gram58_right.bind (run row27516Orientation.signs 21 0xb062603263b132b1b261b06160212180823061206310b210b098b19560948093804396b1b89143919031) = box27516_3_gram60_run0 :=
  box27516_3_gram60_run0_eq

def box27516_3_gram60 : Tree 12 := .close 21 0xb062603263b132b1b261b06160212180823061206310b210b098b19560948093804396b1b89143919031
private theorem box27516_3_gram60_checked : box27516_3_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram60_run (by decide +kernel)

def box27516_3_gram58 : Tree 12 := .split 8 0x82b1b26121603210b195859360212160 1 9 (139907232148642) box27516_3_gram59 box27516_3_gram60
private theorem box27516_3_gram58_checked : box27516_3_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram58_run box27516_3_gram58_left_eq box27516_3_gram58_right_eq box27516_3_gram59_checked box27516_3_gram60_checked

def box27516_3_gram56 : Tree 12 := .split 24 0x82a773416021879071902160974070626021216076406120609440316021216060948043438140318193b09343919031 5 9 (-81742687138230) box27516_3_gram57 box27516_3_gram58
private theorem box27516_3_gram56_checked : box27516_3_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram56_run box27516_3_gram56_left_eq box27516_3_gram56_right_eq box27516_3_gram57_checked box27516_3_gram58_checked

private def box27516_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram55_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_3_gram61_run0 : Option (Grid 12) := box27516_3_gram61_run0Rows.map Grid.ofRows
private theorem box27516_3_gram61_run0_eq : (box27516_3_gram55_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_3_gram61_run0 := by decide +kernel

private theorem box27516_3_gram61_run : box27516_3_gram55_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_3_gram61_run0 :=
  box27516_3_gram61_run0_eq

def box27516_3_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_3_gram61_checked : box27516_3_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram61_run (by decide +kernel)

def box27516_3_gram55 : Tree 12 := .split 1 0x65b9 1 9 (153621664103330) box27516_3_gram56 box27516_3_gram61
private theorem box27516_3_gram55_checked : box27516_3_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram55_run box27516_3_gram55_left_eq box27516_3_gram55_right_eq box27516_3_gram56_checked box27516_3_gram61_checked

private def box27516_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593))).map Grid.toRows)
private def box27516_3_gram62_run0 : Option (Grid 12) := box27516_3_gram62_run0Rows.map Grid.ofRows
private theorem box27516_3_gram62_run0_eq : (box27516_3_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593)) = box27516_3_gram62_run0 := by decide +kernel

private theorem box27516_3_gram62_run : box27516_3_gram54_right.bind (run row27516Orientation.signs 2 0xb8958593) = box27516_3_gram62_run0 :=
  box27516_3_gram62_run0_eq

private def box27516_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram62_run0 0 0 1 9 (165729213480100) false).map Grid.toRows)
private def box27516_3_gram62_left : Option (Grid 12) := box27516_3_gram62_leftRows.map Grid.ofRows
private theorem box27516_3_gram62_left_eq : splitChild? row27516Orientation.signs box27516_3_gram62_run0 0 0 1 9 (165729213480100) false = box27516_3_gram62_left := by decide +kernel

private def box27516_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram62_run0 0 0 1 9 (165729213480100) true).map Grid.toRows)
private def box27516_3_gram62_right : Option (Grid 12) := box27516_3_gram62_rightRows.map Grid.ofRows
private theorem box27516_3_gram62_right_eq : splitChild? row27516Orientation.signs box27516_3_gram62_run0 0 0 1 9 (165729213480100) true = box27516_3_gram62_right := by decide +kernel

private def box27516_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram62_left.bind (run row27516Orientation.signs 16 0x7062602187902160764060947062403176406094804343814031819343919031))).map Grid.toRows)
private def box27516_3_gram63_run0 : Option (Grid 12) := box27516_3_gram63_run0Rows.map Grid.ofRows
private theorem box27516_3_gram63_run0_eq : (box27516_3_gram62_left.bind (run row27516Orientation.signs 16 0x7062602187902160764060947062403176406094804343814031819343919031)) = box27516_3_gram63_run0 := by decide +kernel

private theorem box27516_3_gram63_run : box27516_3_gram62_left.bind (run row27516Orientation.signs 16 0x7062602187902160764060947062403176406094804343814031819343919031) = box27516_3_gram63_run0 :=
  box27516_3_gram63_run0_eq

private def box27516_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram63_run0 0 0 5 9 (-38466405817172) false).map Grid.toRows)
private def box27516_3_gram63_left : Option (Grid 12) := box27516_3_gram63_leftRows.map Grid.ofRows
private theorem box27516_3_gram63_left_eq : splitChild? row27516Orientation.signs box27516_3_gram63_run0 0 0 5 9 (-38466405817172) false = box27516_3_gram63_left := by decide +kernel

private def box27516_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram63_run0 0 0 5 9 (-38466405817172) true).map Grid.toRows)
private def box27516_3_gram63_right : Option (Grid 12) := box27516_3_gram63_rightRows.map Grid.ofRows
private theorem box27516_3_gram63_right_eq : splitChild? row27516Orientation.signs box27516_3_gram63_run0 0 0 5 9 (-38466405817172) true = box27516_3_gram63_right := by decide +kernel

private def box27516_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram63_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_3_gram64_run0 : Option (Grid 12) := box27516_3_gram64_run0Rows.map Grid.ofRows
private theorem box27516_3_gram64_run0_eq : (box27516_3_gram63_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_3_gram64_run0 := by decide +kernel

private theorem box27516_3_gram64_run : box27516_3_gram63_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_3_gram64_run0 :=
  box27516_3_gram64_run0_eq

private def box27516_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram64_run0 0 0 1 9 (145961006837027) false).map Grid.toRows)
private def box27516_3_gram64_left : Option (Grid 12) := box27516_3_gram64_leftRows.map Grid.ofRows
private theorem box27516_3_gram64_left_eq : splitChild? row27516Orientation.signs box27516_3_gram64_run0 0 0 1 9 (145961006837027) false = box27516_3_gram64_left := by decide +kernel

private def box27516_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_3_gram64_run0 0 0 1 9 (145961006837027) true).map Grid.toRows)
private def box27516_3_gram64_right : Option (Grid 12) := box27516_3_gram64_rightRows.map Grid.ofRows
private theorem box27516_3_gram64_right_eq : splitChild? row27516Orientation.signs box27516_3_gram64_run0 0 0 1 9 (145961006837027) true = box27516_3_gram64_right := by decide +kernel

private def box27516_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031))).map Grid.toRows)
private def box27516_3_gram65_run0 : Option (Grid 12) := box27516_3_gram65_run0Rows.map Grid.ofRows
private theorem box27516_3_gram65_run0_eq : (box27516_3_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031)) = box27516_3_gram65_run0 := by decide +kernel

private theorem box27516_3_gram65_run : box27516_3_gram64_left.bind (run row27516Orientation.signs 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031) = box27516_3_gram65_run0 :=
  box27516_3_gram65_run0_eq

def box27516_3_gram65 : Tree 12 := .close 23 0x87a587907590974075a885a787a57062879075909740764075a86094804370624031879076406094439180919031
private theorem box27516_3_gram65_checked : box27516_3_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram64_left = true :=
  Tree.checkToFrom_close_eq box27516_3_gram65_run (by decide +kernel)

private def box27516_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031))).map Grid.toRows)
private def box27516_3_gram66_run0 : Option (Grid 12) := box27516_3_gram66_run0Rows.map Grid.ofRows
private theorem box27516_3_gram66_run0_eq : (box27516_3_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031)) = box27516_3_gram66_run0 := by decide +kernel

private theorem box27516_3_gram66_run : box27516_3_gram64_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031) = box27516_3_gram66_run0 :=
  box27516_3_gram66_run0_eq

def box27516_3_gram66 : Tree 12 := .close 7 0x6120609440818031819396b19031
private theorem box27516_3_gram66_checked : box27516_3_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram66_run (by decide +kernel)

def box27516_3_gram64 : Tree 12 := .split 1 0x8593 1 9 (145961006837027) box27516_3_gram65 box27516_3_gram66
private theorem box27516_3_gram64_checked : box27516_3_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram64_run box27516_3_gram64_left_eq box27516_3_gram64_right_eq box27516_3_gram65_checked box27516_3_gram66_checked

private def box27516_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram63_right.bind (run row27516Orientation.signs 28 0x90a7a095a9537062a970764070a9a398a095a983a970a398a395a095a983a0835031a3985097a395a98375a8a398a395a985859385b953b9))).map Grid.toRows)
private def box27516_3_gram67_run0 : Option (Grid 12) := box27516_3_gram67_run0Rows.map Grid.ofRows
private theorem box27516_3_gram67_run0_eq : (box27516_3_gram63_right.bind (run row27516Orientation.signs 28 0x90a7a095a9537062a970764070a9a398a095a983a970a398a395a095a983a0835031a3985097a395a98375a8a398a395a985859385b953b9)) = box27516_3_gram67_run0 := by decide +kernel

private theorem box27516_3_gram67_run : box27516_3_gram63_right.bind (run row27516Orientation.signs 28 0x90a7a095a9537062a970764070a9a398a095a983a970a398a395a095a983a0835031a3985097a395a98375a8a398a395a985859385b953b9) = box27516_3_gram67_run0 :=
  box27516_3_gram67_run0_eq

def box27516_3_gram67 : Tree 12 := .close 28 0x90a7a095a9537062a970764070a9a398a095a983a970a398a395a095a983a0835031a3985097a395a98375a8a398a395a985859385b953b9
private theorem box27516_3_gram67_checked : box27516_3_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram67_run (by decide +kernel)

def box27516_3_gram63 : Tree 12 := .split 16 0x7062602187902160764060947062403176406094804343814031819343919031 5 9 (-38466405817172) box27516_3_gram64 box27516_3_gram67
private theorem box27516_3_gram63_checked : box27516_3_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_3_gram63_run box27516_3_gram63_left_eq box27516_3_gram63_right_eq box27516_3_gram64_checked box27516_3_gram67_checked

private def box27516_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_3_gram62_right.bind (run row27516Orientation.signs 32 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b19381938093804396b14391b0919031))).map Grid.toRows)
private def box27516_3_gram68_run0 : Option (Grid 12) := box27516_3_gram68_run0Rows.map Grid.ofRows
private theorem box27516_3_gram68_run0_eq : (box27516_3_gram62_right.bind (run row27516Orientation.signs 32 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b19381938093804396b14391b0919031)) = box27516_3_gram68_run0 := by decide +kernel

private theorem box27516_3_gram68_run : box27516_3_gram62_right.bind (run row27516Orientation.signs 32 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b19381938093804396b14391b0919031) = box27516_3_gram68_run0 :=
  box27516_3_gram68_run0_eq

def box27516_3_gram68 : Tree 12 := .close 32 0xb0626081b061602121808270874082306120b210321086b960947062b89160814081b031803184902160764086b96094b19381938093804396b14391b0919031
private theorem box27516_3_gram68_checked : box27516_3_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_3_gram68_run (by decide +kernel)

def box27516_3_gram62 : Tree 12 := .split 2 0xb8958593 1 9 (165729213480100) box27516_3_gram63 box27516_3_gram68
private theorem box27516_3_gram62_checked : box27516_3_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram62_run box27516_3_gram62_left_eq box27516_3_gram62_right_eq box27516_3_gram63_checked box27516_3_gram68_checked

def box27516_3_gram54 : Tree 12 := .split 1 0x96b1 5 9 (-60104546477701) box27516_3_gram55 box27516_3_gram62
private theorem box27516_3_gram54_checked : box27516_3_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram54_run box27516_3_gram54_left_eq box27516_3_gram54_right_eq box27516_3_gram55_checked box27516_3_gram62_checked

def box27516_3_gram20 : Tree 12 := .split 0 0x0 1 9 (126192800193955) box27516_3_gram21 box27516_3_gram54
theorem box27516_3_gram20_checked : box27516_3_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_3_gram20_run box27516_3_gram20_left_eq box27516_3_gram20_right_eq box27516_3_gram21_checked box27516_3_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
