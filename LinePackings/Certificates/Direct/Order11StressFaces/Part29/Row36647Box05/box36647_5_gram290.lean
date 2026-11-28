module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram290_run : box36647_5_gram230_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram230_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram230_right

private def box36647_5_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram230_right 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram290_left : Option (Grid 11) := box36647_5_gram290_leftRows.map Grid.ofRows
private theorem box36647_5_gram290_left_eq : splitChild? row36647Orientation.signs box36647_5_gram230_right 0 0 5 6 (145725307807677) false = box36647_5_gram290_left := by decide +kernel

private def box36647_5_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram230_right 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram290_right : Option (Grid 11) := box36647_5_gram290_rightRows.map Grid.ofRows
private theorem box36647_5_gram290_right_eq : splitChild? row36647Orientation.signs box36647_5_gram230_right 0 0 5 6 (145725307807677) true = box36647_5_gram290_right := by decide +kernel

private def box36647_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram290_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_5_gram291_run0 : Option (Grid 11) := box36647_5_gram291_run0Rows.map Grid.ofRows
private theorem box36647_5_gram291_run0_eq : (box36647_5_gram290_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_5_gram291_run0 := by decide +kernel

private theorem box36647_5_gram291_run : box36647_5_gram290_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_5_gram291_run0 :=
  box36647_5_gram291_run0_eq

private def box36647_5_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram291_run0 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram291_left : Option (Grid 11) := box36647_5_gram291_leftRows.map Grid.ofRows
private theorem box36647_5_gram291_left_eq : splitChild? row36647Orientation.signs box36647_5_gram291_run0 0 0 4 5 (69117883029706) false = box36647_5_gram291_left := by decide +kernel

private def box36647_5_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram291_run0 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram291_right : Option (Grid 11) := box36647_5_gram291_rightRows.map Grid.ofRows
private theorem box36647_5_gram291_right_eq : splitChild? row36647Orientation.signs box36647_5_gram291_run0 0 0 4 5 (69117883029706) true = box36647_5_gram291_right := by decide +kernel

private def box36647_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram291_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram292_run0 : Option (Grid 11) := box36647_5_gram292_run0Rows.map Grid.ofRows
private theorem box36647_5_gram292_run0_eq : (box36647_5_gram291_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram292_run0 := by decide +kernel

private theorem box36647_5_gram292_run : box36647_5_gram291_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram292_run0 :=
  box36647_5_gram292_run0_eq

private def box36647_5_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram292_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram292_left : Option (Grid 11) := box36647_5_gram292_leftRows.map Grid.ofRows
private theorem box36647_5_gram292_left_eq : splitChild? row36647Orientation.signs box36647_5_gram292_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram292_left := by decide +kernel

private def box36647_5_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram292_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram292_right : Option (Grid 11) := box36647_5_gram292_rightRows.map Grid.ofRows
private theorem box36647_5_gram292_right_eq : splitChild? row36647Orientation.signs box36647_5_gram292_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram292_right := by decide +kernel

private def box36647_5_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram292_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_5_gram293_run0 : Option (Grid 11) := box36647_5_gram293_run0Rows.map Grid.ofRows
private theorem box36647_5_gram293_run0_eq : (box36647_5_gram292_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_5_gram293_run0 := by decide +kernel

private theorem box36647_5_gram293_run : box36647_5_gram292_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_5_gram293_run0 :=
  box36647_5_gram293_run0_eq

def box36647_5_gram293 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_5_gram293_checked : box36647_5_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram292_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram293_run (by decide +kernel)

private def box36647_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram292_right.bind (run row36647Orientation.signs 3 0x654242656542))).map Grid.toRows)
private def box36647_5_gram294_run0 : Option (Grid 11) := box36647_5_gram294_run0Rows.map Grid.ofRows
private theorem box36647_5_gram294_run0_eq : (box36647_5_gram292_right.bind (run row36647Orientation.signs 3 0x654242656542)) = box36647_5_gram294_run0 := by decide +kernel

private theorem box36647_5_gram294_run : box36647_5_gram292_right.bind (run row36647Orientation.signs 3 0x654242656542) = box36647_5_gram294_run0 :=
  box36647_5_gram294_run0_eq

def box36647_5_gram294 : Tree 11 := .close 3 0x654242656542
private theorem box36647_5_gram294_checked : box36647_5_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram292_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram294_run (by decide +kernel)

def box36647_5_gram292 : Tree 11 := .split 1 0x4251 4 6 (-120189499548354) box36647_5_gram293 box36647_5_gram294
private theorem box36647_5_gram292_checked : box36647_5_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram291_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram292_run box36647_5_gram292_left_eq box36647_5_gram292_right_eq box36647_5_gram293_checked box36647_5_gram294_checked

private theorem box36647_5_gram295_run : box36647_5_gram291_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram291_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram291_right

private def box36647_5_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram291_right 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram295_left : Option (Grid 11) := box36647_5_gram295_leftRows.map Grid.ofRows
private theorem box36647_5_gram295_left_eq : splitChild? row36647Orientation.signs box36647_5_gram291_right 0 0 4 6 (-120189499548354) false = box36647_5_gram295_left := by decide +kernel

private def box36647_5_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram291_right 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram295_right : Option (Grid 11) := box36647_5_gram295_rightRows.map Grid.ofRows
private theorem box36647_5_gram295_right_eq : splitChild? row36647Orientation.signs box36647_5_gram291_right 0 0 4 6 (-120189499548354) true = box36647_5_gram295_right := by decide +kernel

private def box36647_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram295_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_5_gram296_run0 : Option (Grid 11) := box36647_5_gram296_run0Rows.map Grid.ofRows
private theorem box36647_5_gram296_run0_eq : (box36647_5_gram295_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_5_gram296_run0 := by decide +kernel

private theorem box36647_5_gram296_run : box36647_5_gram295_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_5_gram296_run0 :=
  box36647_5_gram296_run0_eq

private def box36647_5_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram296_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram296_left : Option (Grid 11) := box36647_5_gram296_leftRows.map Grid.ofRows
private theorem box36647_5_gram296_left_eq : splitChild? row36647Orientation.signs box36647_5_gram296_run0 0 0 5 6 (120189499548353) false = box36647_5_gram296_left := by decide +kernel

private def box36647_5_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram296_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram296_right : Option (Grid 11) := box36647_5_gram296_rightRows.map Grid.ofRows
private theorem box36647_5_gram296_right_eq : splitChild? row36647Orientation.signs box36647_5_gram296_run0 0 0 5 6 (120189499548353) true = box36647_5_gram296_right := by decide +kernel

private def box36647_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram296_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_5_gram297_run0 : Option (Grid 11) := box36647_5_gram297_run0Rows.map Grid.ofRows
private theorem box36647_5_gram297_run0_eq : (box36647_5_gram296_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_5_gram297_run0 := by decide +kernel

private theorem box36647_5_gram297_run : box36647_5_gram296_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_5_gram297_run0 :=
  box36647_5_gram297_run0_eq

def box36647_5_gram297 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_5_gram297_checked : box36647_5_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram296_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram297_run (by decide +kernel)

private def box36647_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram296_right.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265))).map Grid.toRows)
private def box36647_5_gram298_run0 : Option (Grid 11) := box36647_5_gram298_run0Rows.map Grid.ofRows
private theorem box36647_5_gram298_run0_eq : (box36647_5_gram296_right.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265)) = box36647_5_gram298_run0 := by decide +kernel

private theorem box36647_5_gram298_run : box36647_5_gram296_right.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265) = box36647_5_gram298_run0 :=
  box36647_5_gram298_run0_eq

def box36647_5_gram298 : Tree 11 := .close 8 0x625454626542425142a621a5a465a265
private theorem box36647_5_gram298_checked : box36647_5_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram298_run (by decide +kernel)

def box36647_5_gram296 : Tree 11 := .split 1 0x42a6 5 6 (120189499548353) box36647_5_gram297 box36647_5_gram298
private theorem box36647_5_gram296_checked : box36647_5_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram296_run box36647_5_gram296_left_eq box36647_5_gram296_right_eq box36647_5_gram297_checked box36647_5_gram298_checked

private def box36647_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram295_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564))).map Grid.toRows)
private def box36647_5_gram299_run0 : Option (Grid 11) := box36647_5_gram299_run0Rows.map Grid.ofRows
private theorem box36647_5_gram299_run0_eq : (box36647_5_gram295_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564)) = box36647_5_gram299_run0 := by decide +kernel

private theorem box36647_5_gram299_run : box36647_5_gram295_right.bind (run row36647Orientation.signs 7 0x425121a642656194915442a69564) = box36647_5_gram299_run0 :=
  box36647_5_gram299_run0_eq

def box36647_5_gram299 : Tree 11 := .close 7 0x425121a642656194915442a69564
private theorem box36647_5_gram299_checked : box36647_5_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram299_run (by decide +kernel)

def box36647_5_gram295 : Tree 11 := .split 0 0x0 4 6 (-120189499548354) box36647_5_gram296 box36647_5_gram299
private theorem box36647_5_gram295_checked : box36647_5_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram291_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram295_run box36647_5_gram295_left_eq box36647_5_gram295_right_eq box36647_5_gram296_checked box36647_5_gram299_checked

def box36647_5_gram291 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (69117883029706) box36647_5_gram292 box36647_5_gram295
private theorem box36647_5_gram291_checked : box36647_5_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram290_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram291_run box36647_5_gram291_left_eq box36647_5_gram291_right_eq box36647_5_gram292_checked box36647_5_gram295_checked

private def box36647_5_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram290_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652))).map Grid.toRows)
private def box36647_5_gram300_run0 : Option (Grid 11) := box36647_5_gram300_run0Rows.map Grid.ofRows
private theorem box36647_5_gram300_run0_eq : (box36647_5_gram290_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652)) = box36647_5_gram300_run0 := by decide +kernel

private def box36647_5_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram300_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_5_gram300_run8 : Option (Grid 11) := box36647_5_gram300_run8Rows.map Grid.ofRows
private theorem box36647_5_gram300_run8_eq : (box36647_5_gram300_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_5_gram300_run8 := by decide +kernel

private theorem box36647_5_gram300_run : box36647_5_gram290_right.bind (run row36647Orientation.signs 10 0x2150506260525062605242969276a26550627652) = box36647_5_gram300_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2150506260525062605242969276a26550627652 box36647_5_gram300_run0_eq (box36647_5_gram300_run8_eq)

private def box36647_5_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram300_run8 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram300_left : Option (Grid 11) := box36647_5_gram300_leftRows.map Grid.ofRows
private theorem box36647_5_gram300_left_eq : splitChild? row36647Orientation.signs box36647_5_gram300_run8 0 0 4 5 (69117883029706) false = box36647_5_gram300_left := by decide +kernel

private def box36647_5_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram300_run8 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram300_right : Option (Grid 11) := box36647_5_gram300_rightRows.map Grid.ofRows
private theorem box36647_5_gram300_right_eq : splitChild? row36647Orientation.signs box36647_5_gram300_run8 0 0 4 5 (69117883029706) true = box36647_5_gram300_right := by decide +kernel

private def box36647_5_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram300_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram301_run0 : Option (Grid 11) := box36647_5_gram301_run0Rows.map Grid.ofRows
private theorem box36647_5_gram301_run0_eq : (box36647_5_gram300_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram301_run0 := by decide +kernel

private theorem box36647_5_gram301_run : box36647_5_gram300_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram301_run0 :=
  box36647_5_gram301_run0_eq

private def box36647_5_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram301_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram301_left : Option (Grid 11) := box36647_5_gram301_leftRows.map Grid.ofRows
private theorem box36647_5_gram301_left_eq : splitChild? row36647Orientation.signs box36647_5_gram301_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram301_left := by decide +kernel

private def box36647_5_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram301_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram301_right : Option (Grid 11) := box36647_5_gram301_rightRows.map Grid.ofRows
private theorem box36647_5_gram301_right_eq : splitChild? row36647Orientation.signs box36647_5_gram301_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram301_right := by decide +kernel

private theorem box36647_5_gram302_run : box36647_5_gram301_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram301_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram301_left

private def box36647_5_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram301_left 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram302_left : Option (Grid 11) := box36647_5_gram302_leftRows.map Grid.ofRows
private theorem box36647_5_gram302_left_eq : splitChild? row36647Orientation.signs box36647_5_gram301_left 0 0 5 6 (171261116067000) false = box36647_5_gram302_left := by decide +kernel

private def box36647_5_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram301_left 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram302_right : Option (Grid 11) := box36647_5_gram302_rightRows.map Grid.ofRows
private theorem box36647_5_gram302_right_eq : splitChild? row36647Orientation.signs box36647_5_gram301_left 0 0 5 6 (171261116067000) true = box36647_5_gram302_right := by decide +kernel

private def box36647_5_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram302_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265))).map Grid.toRows)
private def box36647_5_gram303_run0 : Option (Grid 11) := box36647_5_gram303_run0Rows.map Grid.ofRows
private theorem box36647_5_gram303_run0_eq : (box36647_5_gram302_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265)) = box36647_5_gram303_run0 := by decide +kernel

private theorem box36647_5_gram303_run : box36647_5_gram302_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a5a465a265) = box36647_5_gram303_run0 :=
  box36647_5_gram303_run0_eq

def box36647_5_gram303 : Tree 11 := .close 8 0x526464526542425142a621a5a465a265
private theorem box36647_5_gram303_checked : box36647_5_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram302_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram303_run (by decide +kernel)

private def box36647_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram302_right.bind (run row36647Orientation.signs 8 0x9462645292a1425121a942969154956292a1a9616194a9649154615221a5a2659564))).map Grid.toRows)
private def box36647_5_gram304_run0 : Option (Grid 11) := box36647_5_gram304_run0Rows.map Grid.ofRows
private theorem box36647_5_gram304_run0_eq : (box36647_5_gram302_right.bind (run row36647Orientation.signs 8 0x9462645292a1425121a942969154956292a1a9616194a9649154615221a5a2659564)) = box36647_5_gram304_run0 := by decide +kernel

private def box36647_5_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram304_run0.bind (run row36647Orientation.signs 8 0x9462645292a1425121a942969154956292a1))).map Grid.toRows)
private def box36647_5_gram304_run8 : Option (Grid 11) := box36647_5_gram304_run8Rows.map Grid.ofRows
private theorem box36647_5_gram304_run8_eq : (box36647_5_gram304_run0.bind (run row36647Orientation.signs 8 0x9462645292a1425121a942969154956292a1)) = box36647_5_gram304_run8 := by decide +kernel

private def box36647_5_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram304_run8.bind (run row36647Orientation.signs 1 0x9462))).map Grid.toRows)
private def box36647_5_gram304_run16 : Option (Grid 11) := box36647_5_gram304_run16Rows.map Grid.ofRows
private theorem box36647_5_gram304_run16_eq : (box36647_5_gram304_run8.bind (run row36647Orientation.signs 1 0x9462)) = box36647_5_gram304_run16 := by decide +kernel

private theorem box36647_5_gram304_run : box36647_5_gram302_right.bind (run row36647Orientation.signs 17 0x9462645292a1425121a942969154956292a1a9616194a9649154615221a5a2659564) = box36647_5_gram304_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x9462645292a1425121a942969154956292a1a9616194a9649154615221a5a2659564 box36647_5_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x9462645292a1425121a942969154956292a1 box36647_5_gram304_run8_eq (box36647_5_gram304_run16_eq))

def box36647_5_gram304 : Tree 11 := .close 17 0x9462645292a1425121a942969154956292a1a9616194a9649154615221a5a2659564
private theorem box36647_5_gram304_checked : box36647_5_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram304_run (by decide +kernel)

def box36647_5_gram302 : Tree 11 := .split 0 0x0 5 6 (171261116067000) box36647_5_gram303 box36647_5_gram304
private theorem box36647_5_gram302_checked : box36647_5_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram301_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram302_run box36647_5_gram302_left_eq box36647_5_gram302_right_eq box36647_5_gram303_checked box36647_5_gram304_checked

private def box36647_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram301_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_5_gram305_run0 : Option (Grid 11) := box36647_5_gram305_run0Rows.map Grid.ofRows
private theorem box36647_5_gram305_run0_eq : (box36647_5_gram301_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_5_gram305_run0 := by decide +kernel

private theorem box36647_5_gram305_run : box36647_5_gram301_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_5_gram305_run0 :=
  box36647_5_gram305_run0_eq

private def box36647_5_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram305_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram305_left : Option (Grid 11) := box36647_5_gram305_leftRows.map Grid.ofRows
private theorem box36647_5_gram305_left_eq : splitChild? row36647Orientation.signs box36647_5_gram305_run0 0 0 5 6 (171261116067000) false = box36647_5_gram305_left := by decide +kernel

private def box36647_5_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram305_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram305_right : Option (Grid 11) := box36647_5_gram305_rightRows.map Grid.ofRows
private theorem box36647_5_gram305_right_eq : splitChild? row36647Orientation.signs box36647_5_gram305_run0 0 0 5 6 (171261116067000) true = box36647_5_gram305_right := by decide +kernel

private def box36647_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram305_left.bind (run row36647Orientation.signs 3 0x42a6a4654265))).map Grid.toRows)
private def box36647_5_gram306_run0 : Option (Grid 11) := box36647_5_gram306_run0Rows.map Grid.ofRows
private theorem box36647_5_gram306_run0_eq : (box36647_5_gram305_left.bind (run row36647Orientation.signs 3 0x42a6a4654265)) = box36647_5_gram306_run0 := by decide +kernel

private theorem box36647_5_gram306_run : box36647_5_gram305_left.bind (run row36647Orientation.signs 3 0x42a6a4654265) = box36647_5_gram306_run0 :=
  box36647_5_gram306_run0_eq

def box36647_5_gram306 : Tree 11 := .close 3 0x42a6a4654265
private theorem box36647_5_gram306_checked : box36647_5_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram305_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram306_run (by decide +kernel)

private def box36647_5_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram305_right.bind (run row36647Orientation.signs 5 0x65424276769474627652))).map Grid.toRows)
private def box36647_5_gram307_run0 : Option (Grid 11) := box36647_5_gram307_run0Rows.map Grid.ofRows
private theorem box36647_5_gram307_run0_eq : (box36647_5_gram305_right.bind (run row36647Orientation.signs 5 0x65424276769474627652)) = box36647_5_gram307_run0 := by decide +kernel

private theorem box36647_5_gram307_run : box36647_5_gram305_right.bind (run row36647Orientation.signs 5 0x65424276769474627652) = box36647_5_gram307_run0 :=
  box36647_5_gram307_run0_eq

def box36647_5_gram307 : Tree 11 := .close 5 0x65424276769474627652
private theorem box36647_5_gram307_checked : box36647_5_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram305_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram307_run (by decide +kernel)

def box36647_5_gram305 : Tree 11 := .split 1 0x4296 5 6 (171261116067000) box36647_5_gram306 box36647_5_gram307
private theorem box36647_5_gram305_checked : box36647_5_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram301_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram305_run box36647_5_gram305_left_eq box36647_5_gram305_right_eq box36647_5_gram306_checked box36647_5_gram307_checked

def box36647_5_gram301 : Tree 11 := .split 1 0x4251 4 6 (-120189499548354) box36647_5_gram302 box36647_5_gram305
private theorem box36647_5_gram301_checked : box36647_5_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram300_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram301_run box36647_5_gram301_left_eq box36647_5_gram301_right_eq box36647_5_gram302_checked box36647_5_gram305_checked

private def box36647_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram300_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram308_run0 : Option (Grid 11) := box36647_5_gram308_run0Rows.map Grid.ofRows
private theorem box36647_5_gram308_run0_eq : (box36647_5_gram300_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram308_run0 := by decide +kernel

private theorem box36647_5_gram308_run : box36647_5_gram300_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram308_run0 :=
  box36647_5_gram308_run0_eq

private def box36647_5_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram308_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram308_left : Option (Grid 11) := box36647_5_gram308_leftRows.map Grid.ofRows
private theorem box36647_5_gram308_left_eq : splitChild? row36647Orientation.signs box36647_5_gram308_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram308_left := by decide +kernel

private def box36647_5_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram308_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram308_right : Option (Grid 11) := box36647_5_gram308_rightRows.map Grid.ofRows
private theorem box36647_5_gram308_right_eq : splitChild? row36647Orientation.signs box36647_5_gram308_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram308_right := by decide +kernel

private def box36647_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram308_left.bind (run row36647Orientation.signs 8 0x4296926492549562425121a94296a9649254a45242969254429692a19154a9649564))).map Grid.toRows)
private def box36647_5_gram309_run0 : Option (Grid 11) := box36647_5_gram309_run0Rows.map Grid.ofRows
private theorem box36647_5_gram309_run0_eq : (box36647_5_gram308_left.bind (run row36647Orientation.signs 8 0x4296926492549562425121a94296a9649254a45242969254429692a19154a9649564)) = box36647_5_gram309_run0 := by decide +kernel

private def box36647_5_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram309_run0.bind (run row36647Orientation.signs 8 0x4296926492549562425121a94296a9649254))).map Grid.toRows)
private def box36647_5_gram309_run8 : Option (Grid 11) := box36647_5_gram309_run8Rows.map Grid.ofRows
private theorem box36647_5_gram309_run8_eq : (box36647_5_gram309_run0.bind (run row36647Orientation.signs 8 0x4296926492549562425121a94296a9649254)) = box36647_5_gram309_run8 := by decide +kernel

private def box36647_5_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram309_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_5_gram309_run16 : Option (Grid 11) := box36647_5_gram309_run16Rows.map Grid.ofRows
private theorem box36647_5_gram309_run16_eq : (box36647_5_gram309_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_5_gram309_run16 := by decide +kernel

private theorem box36647_5_gram309_run : box36647_5_gram308_left.bind (run row36647Orientation.signs 17 0x4296926492549562425121a94296a9649254a45242969254429692a19154a9649564) = box36647_5_gram309_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x4296926492549562425121a94296a9649254a45242969254429692a19154a9649564 box36647_5_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x4296926492549562425121a94296a9649254 box36647_5_gram309_run8_eq (box36647_5_gram309_run16_eq))

def box36647_5_gram309 : Tree 11 := .close 17 0x4296926492549562425121a94296a9649254a45242969254429692a19154a9649564
private theorem box36647_5_gram309_checked : box36647_5_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram308_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram309_run (by decide +kernel)

private def box36647_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram308_right.bind (run row36647Orientation.signs 8 0x42969274726474627642429776947462))).map Grid.toRows)
private def box36647_5_gram310_run0 : Option (Grid 11) := box36647_5_gram310_run0Rows.map Grid.ofRows
private theorem box36647_5_gram310_run0_eq : (box36647_5_gram308_right.bind (run row36647Orientation.signs 8 0x42969274726474627642429776947462)) = box36647_5_gram310_run0 := by decide +kernel

private theorem box36647_5_gram310_run : box36647_5_gram308_right.bind (run row36647Orientation.signs 8 0x42969274726474627642429776947462) = box36647_5_gram310_run0 :=
  box36647_5_gram310_run0_eq

def box36647_5_gram310 : Tree 11 := .close 8 0x42969274726474627642429776947462
private theorem box36647_5_gram310_checked : box36647_5_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram308_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram310_run (by decide +kernel)

def box36647_5_gram308 : Tree 11 := .split 1 0x4251 4 6 (-120189499548354) box36647_5_gram309 box36647_5_gram310
private theorem box36647_5_gram308_checked : box36647_5_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram300_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram308_run box36647_5_gram308_left_eq box36647_5_gram308_right_eq box36647_5_gram309_checked box36647_5_gram310_checked

def box36647_5_gram300 : Tree 11 := .split 10 0x2150506260525062605242969276a26550627652 4 5 (69117883029706) box36647_5_gram301 box36647_5_gram308
private theorem box36647_5_gram300_checked : box36647_5_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram290_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram300_run box36647_5_gram300_left_eq box36647_5_gram300_right_eq box36647_5_gram301_checked box36647_5_gram308_checked

def box36647_5_gram290 : Tree 11 := .split 0 0x0 5 6 (145725307807677) box36647_5_gram291 box36647_5_gram300
theorem box36647_5_gram290_checked : box36647_5_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram290_run box36647_5_gram290_left_eq box36647_5_gram290_right_eq box36647_5_gram291_checked box36647_5_gram300_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
