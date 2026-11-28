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
private theorem box36647_5_gram448_run : box36647_5_gram420_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram420_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram420_right

private def box36647_5_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram420_right 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram448_left : Option (Grid 11) := box36647_5_gram448_leftRows.map Grid.ofRows
private theorem box36647_5_gram448_left_eq : splitChild? row36647Orientation.signs box36647_5_gram420_right 0 0 5 6 (145725307807677) false = box36647_5_gram448_left := by decide +kernel

private def box36647_5_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram420_right 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram448_right : Option (Grid 11) := box36647_5_gram448_rightRows.map Grid.ofRows
private theorem box36647_5_gram448_right_eq : splitChild? row36647Orientation.signs box36647_5_gram420_right 0 0 5 6 (145725307807677) true = box36647_5_gram448_right := by decide +kernel

private def box36647_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram448_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_5_gram449_run0 : Option (Grid 11) := box36647_5_gram449_run0Rows.map Grid.ofRows
private theorem box36647_5_gram449_run0_eq : (box36647_5_gram448_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_5_gram449_run0 := by decide +kernel

private theorem box36647_5_gram449_run : box36647_5_gram448_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_5_gram449_run0 :=
  box36647_5_gram449_run0_eq

private def box36647_5_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram449_run0 0 0 4 5 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram449_left : Option (Grid 11) := box36647_5_gram449_leftRows.map Grid.ofRows
private theorem box36647_5_gram449_left_eq : splitChild? row36647Orientation.signs box36647_5_gram449_run0 0 0 4 5 (120189499548353) false = box36647_5_gram449_left := by decide +kernel

private def box36647_5_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram449_run0 0 0 4 5 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram449_right : Option (Grid 11) := box36647_5_gram449_rightRows.map Grid.ofRows
private theorem box36647_5_gram449_right_eq : splitChild? row36647Orientation.signs box36647_5_gram449_run0 0 0 4 5 (120189499548353) true = box36647_5_gram449_right := by decide +kernel

private theorem box36647_5_gram450_run : box36647_5_gram449_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram449_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram449_left

private def box36647_5_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram449_left 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram450_left : Option (Grid 11) := box36647_5_gram450_leftRows.map Grid.ofRows
private theorem box36647_5_gram450_left_eq : splitChild? row36647Orientation.signs box36647_5_gram449_left 0 0 4 6 (-120189499548354) false = box36647_5_gram450_left := by decide +kernel

private def box36647_5_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram449_left 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram450_right : Option (Grid 11) := box36647_5_gram450_rightRows.map Grid.ofRows
private theorem box36647_5_gram450_right_eq : splitChild? row36647Orientation.signs box36647_5_gram449_left 0 0 4 6 (-120189499548354) true = box36647_5_gram450_right := by decide +kernel

private def box36647_5_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram450_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_5_gram451_run0 : Option (Grid 11) := box36647_5_gram451_run0Rows.map Grid.ofRows
private theorem box36647_5_gram451_run0_eq : (box36647_5_gram450_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_5_gram451_run0 := by decide +kernel

private theorem box36647_5_gram451_run : box36647_5_gram450_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_5_gram451_run0 :=
  box36647_5_gram451_run0_eq

private def box36647_5_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram451_run0 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram451_left : Option (Grid 11) := box36647_5_gram451_leftRows.map Grid.ofRows
private theorem box36647_5_gram451_left_eq : splitChild? row36647Orientation.signs box36647_5_gram451_run0 0 0 5 6 (120189499548353) false = box36647_5_gram451_left := by decide +kernel

private def box36647_5_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram451_run0 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram451_right : Option (Grid 11) := box36647_5_gram451_rightRows.map Grid.ofRows
private theorem box36647_5_gram451_right_eq : splitChild? row36647Orientation.signs box36647_5_gram451_run0 0 0 5 6 (120189499548353) true = box36647_5_gram451_right := by decide +kernel

private def box36647_5_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram451_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152))).map Grid.toRows)
private def box36647_5_gram452_run0 : Option (Grid 11) := box36647_5_gram452_run0Rows.map Grid.ofRows
private theorem box36647_5_gram452_run0_eq : (box36647_5_gram451_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152)) = box36647_5_gram452_run0 := by decide +kernel

private theorem box36647_5_gram452_run : box36647_5_gram451_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152) = box36647_5_gram452_run0 :=
  box36647_5_gram452_run0_eq

def box36647_5_gram452 : Tree 11 := .close 6 0x6542425142a621a6a2656152
private theorem box36647_5_gram452_checked : box36647_5_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram451_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram452_run (by decide +kernel)

private def box36647_5_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram451_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a964a462a452425142a621a5a265))).map Grid.toRows)
private def box36647_5_gram453_run0 : Option (Grid 11) := box36647_5_gram453_run0Rows.map Grid.ofRows
private theorem box36647_5_gram453_run0_eq : (box36647_5_gram451_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a964a462a452425142a621a5a265)) = box36647_5_gram453_run0 := by decide +kernel

private def box36647_5_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram453_run0.bind (run row36647Orientation.signs 3 0x425121a94296))).map Grid.toRows)
private def box36647_5_gram453_run8 : Option (Grid 11) := box36647_5_gram453_run8Rows.map Grid.ofRows
private theorem box36647_5_gram453_run8_eq : (box36647_5_gram453_run0.bind (run row36647Orientation.signs 3 0x425121a94296)) = box36647_5_gram453_run8 := by decide +kernel

private theorem box36647_5_gram453_run : box36647_5_gram451_right.bind (run row36647Orientation.signs 11 0x425121a9429692a4a964a462a452425142a621a5a265) = box36647_5_gram453_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a9429692a4a964a462a452425142a621a5a265 box36647_5_gram453_run0_eq (box36647_5_gram453_run8_eq)

def box36647_5_gram453 : Tree 11 := .close 11 0x425121a9429692a4a964a462a452425142a621a5a265
private theorem box36647_5_gram453_checked : box36647_5_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram451_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram453_run (by decide +kernel)

def box36647_5_gram451 : Tree 11 := .split 3 0x619491549564 5 6 (120189499548353) box36647_5_gram452 box36647_5_gram453
private theorem box36647_5_gram451_checked : box36647_5_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram450_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram451_run box36647_5_gram451_left_eq box36647_5_gram451_right_eq box36647_5_gram452_checked box36647_5_gram453_checked

private def box36647_5_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram450_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a4659564))).map Grid.toRows)
private def box36647_5_gram454_run0 : Option (Grid 11) := box36647_5_gram454_run0Rows.map Grid.ofRows
private theorem box36647_5_gram454_run0_eq : (box36647_5_gram450_right.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a4659564)) = box36647_5_gram454_run0 := by decide +kernel

private def box36647_5_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram454_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram454_run8 : Option (Grid 11) := box36647_5_gram454_run8Rows.map Grid.ofRows
private theorem box36647_5_gram454_run8_eq : (box36647_5_gram454_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram454_run8 := by decide +kernel

private theorem box36647_5_gram454_run : box36647_5_gram450_right.bind (run row36647Orientation.signs 10 0x6542425121a6426561949154615242a6a4659564) = box36647_5_gram454_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a6426561949154615242a6a4659564 box36647_5_gram454_run0_eq (box36647_5_gram454_run8_eq)

def box36647_5_gram454 : Tree 11 := .close 10 0x6542425121a6426561949154615242a6a4659564
private theorem box36647_5_gram454_checked : box36647_5_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram450_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram454_run (by decide +kernel)

def box36647_5_gram450 : Tree 11 := .split 0 0x0 4 6 (-120189499548354) box36647_5_gram451 box36647_5_gram454
private theorem box36647_5_gram450_checked : box36647_5_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram449_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram450_run box36647_5_gram450_left_eq box36647_5_gram450_right_eq box36647_5_gram451_checked box36647_5_gram454_checked

private def box36647_5_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram449_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_5_gram455_run0 : Option (Grid 11) := box36647_5_gram455_run0Rows.map Grid.ofRows
private theorem box36647_5_gram455_run0_eq : (box36647_5_gram449_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_5_gram455_run0 := by decide +kernel

private theorem box36647_5_gram455_run : box36647_5_gram449_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_5_gram455_run0 :=
  box36647_5_gram455_run0_eq

private def box36647_5_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram455_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram455_left : Option (Grid 11) := box36647_5_gram455_leftRows.map Grid.ofRows
private theorem box36647_5_gram455_left_eq : splitChild? row36647Orientation.signs box36647_5_gram455_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram455_left := by decide +kernel

private def box36647_5_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram455_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram455_right : Option (Grid 11) := box36647_5_gram455_rightRows.map Grid.ofRows
private theorem box36647_5_gram455_right_eq : splitChild? row36647Orientation.signs box36647_5_gram455_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram455_right := by decide +kernel

private def box36647_5_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram455_left.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1a96121a961949154615221a9a9649564))).map Grid.toRows)
private def box36647_5_gram456_run0 : Option (Grid 11) := box36647_5_gram456_run0Rows.map Grid.ofRows
private theorem box36647_5_gram456_run0_eq : (box36647_5_gram455_left.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1a96121a961949154615221a9a9649564)) = box36647_5_gram456_run0 := by decide +kernel

private def box36647_5_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram456_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1))).map Grid.toRows)
private def box36647_5_gram456_run8 : Option (Grid 11) := box36647_5_gram456_run8Rows.map Grid.ofRows
private theorem box36647_5_gram456_run8_eq : (box36647_5_gram456_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1)) = box36647_5_gram456_run8 := by decide +kernel

private def box36647_5_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram456_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152))).map Grid.toRows)
private def box36647_5_gram456_run16 : Option (Grid 11) := box36647_5_gram456_run16Rows.map Grid.ofRows
private theorem box36647_5_gram456_run16_eq : (box36647_5_gram456_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a2649164a4626152)) = box36647_5_gram456_run16 := by decide +kernel

private theorem box36647_5_gram456_run : box36647_5_gram455_left.bind (run row36647Orientation.signs 24 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1a96121a961949154615221a9a9649564) = box36647_5_gram456_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1a96121a961949154615221a9a9649564 box36647_5_gram456_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1 box36647_5_gram456_run8_eq (box36647_5_gram456_run16_eq))

def box36647_5_gram456 : Tree 11 := .close 24 0x425121a9429692a4a2649164a4626152a961425121a9429661949164615292a1a96121a961949154615221a9a9649564
private theorem box36647_5_gram456_checked : box36647_5_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram455_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram456_run (by decide +kernel)

private def box36647_5_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram455_right.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a6619491649154615221a96194a9649564))).map Grid.toRows)
private def box36647_5_gram457_run0 : Option (Grid 11) := box36647_5_gram457_run0Rows.map Grid.ofRows
private theorem box36647_5_gram457_run0_eq : (box36647_5_gram455_right.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a6619491649154615221a96194a9649564)) = box36647_5_gram457_run0 := by decide +kernel

private def box36647_5_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram457_run0.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a6))).map Grid.toRows)
private def box36647_5_gram457_run8 : Option (Grid 11) := box36647_5_gram457_run8Rows.map Grid.ofRows
private theorem box36647_5_gram457_run8_eq : (box36647_5_gram457_run0.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a6)) = box36647_5_gram457_run8 := by decide +kernel

private theorem box36647_5_gram457_run : box36647_5_gram455_right.bind (run row36647Orientation.signs 16 0xa1646154a46261526542425142a621a6619491649154615221a96194a9649564) = box36647_5_gram457_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa1646154a46261526542425142a621a6619491649154615221a96194a9649564 box36647_5_gram457_run0_eq (box36647_5_gram457_run8_eq)

def box36647_5_gram457 : Tree 11 := .close 16 0xa1646154a46261526542425142a621a6619491649154615221a96194a9649564
private theorem box36647_5_gram457_checked : box36647_5_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram455_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram457_run (by decide +kernel)

def box36647_5_gram455 : Tree 11 := .split 2 0x9154a451 4 6 (-120189499548354) box36647_5_gram456 box36647_5_gram457
private theorem box36647_5_gram455_checked : box36647_5_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram449_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram455_run box36647_5_gram455_left_eq box36647_5_gram455_right_eq box36647_5_gram456_checked box36647_5_gram457_checked

def box36647_5_gram449 : Tree 11 := .split 2 0x21a5a265 4 5 (120189499548353) box36647_5_gram450 box36647_5_gram455
private theorem box36647_5_gram449_checked : box36647_5_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram448_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram449_run box36647_5_gram449_left_eq box36647_5_gram449_right_eq box36647_5_gram450_checked box36647_5_gram455_checked

private def box36647_5_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram448_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a2506295a6927642a5a2657652))).map Grid.toRows)
private def box36647_5_gram458_run0 : Option (Grid 11) := box36647_5_gram458_run0Rows.map Grid.ofRows
private theorem box36647_5_gram458_run0_eq : (box36647_5_gram448_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a2506295a6927642a5a2657652)) = box36647_5_gram458_run0 := by decide +kernel

private def box36647_5_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram458_run0.bind (run row36647Orientation.signs 6 0x615221505062605250626052))).map Grid.toRows)
private def box36647_5_gram458_run8 : Option (Grid 11) := box36647_5_gram458_run8Rows.map Grid.ofRows
private theorem box36647_5_gram458_run8_eq : (box36647_5_gram458_run0.bind (run row36647Orientation.signs 6 0x615221505062605250626052)) = box36647_5_gram458_run8 := by decide +kernel

private theorem box36647_5_gram458_run : box36647_5_gram448_right.bind (run row36647Orientation.signs 14 0x615221505062605250626052745171a2506295a6927642a5a2657652) = box36647_5_gram458_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x615221505062605250626052745171a2506295a6927642a5a2657652 box36647_5_gram458_run0_eq (box36647_5_gram458_run8_eq)

private def box36647_5_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram458_run8 0 0 4 5 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram458_left : Option (Grid 11) := box36647_5_gram458_leftRows.map Grid.ofRows
private theorem box36647_5_gram458_left_eq : splitChild? row36647Orientation.signs box36647_5_gram458_run8 0 0 4 5 (120189499548353) false = box36647_5_gram458_left := by decide +kernel

private def box36647_5_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram458_run8 0 0 4 5 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram458_right : Option (Grid 11) := box36647_5_gram458_rightRows.map Grid.ofRows
private theorem box36647_5_gram458_right_eq : splitChild? row36647Orientation.signs box36647_5_gram458_run8 0 0 4 5 (120189499548353) true = box36647_5_gram458_right := by decide +kernel

private def box36647_5_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram458_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_5_gram459_run0 : Option (Grid 11) := box36647_5_gram459_run0Rows.map Grid.ofRows
private theorem box36647_5_gram459_run0_eq : (box36647_5_gram458_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_5_gram459_run0 := by decide +kernel

private theorem box36647_5_gram459_run : box36647_5_gram458_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_5_gram459_run0 :=
  box36647_5_gram459_run0_eq

private def box36647_5_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram459_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram459_left : Option (Grid 11) := box36647_5_gram459_leftRows.map Grid.ofRows
private theorem box36647_5_gram459_left_eq : splitChild? row36647Orientation.signs box36647_5_gram459_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram459_left := by decide +kernel

private def box36647_5_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram459_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram459_right : Option (Grid 11) := box36647_5_gram459_rightRows.map Grid.ofRows
private theorem box36647_5_gram459_right_eq : splitChild? row36647Orientation.signs box36647_5_gram459_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram459_right := by decide +kernel

private def box36647_5_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram459_left.bind (run row36647Orientation.signs 8 0x9264425121a94296a964a45292a14296915492a1a9649564))).map Grid.toRows)
private def box36647_5_gram460_run0 : Option (Grid 11) := box36647_5_gram460_run0Rows.map Grid.ofRows
private theorem box36647_5_gram460_run0_eq : (box36647_5_gram459_left.bind (run row36647Orientation.signs 8 0x9264425121a94296a964a45292a14296915492a1a9649564)) = box36647_5_gram460_run0 := by decide +kernel

private def box36647_5_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram460_run0.bind (run row36647Orientation.signs 4 0x9264425121a94296))).map Grid.toRows)
private def box36647_5_gram460_run8 : Option (Grid 11) := box36647_5_gram460_run8Rows.map Grid.ofRows
private theorem box36647_5_gram460_run8_eq : (box36647_5_gram460_run0.bind (run row36647Orientation.signs 4 0x9264425121a94296)) = box36647_5_gram460_run8 := by decide +kernel

private theorem box36647_5_gram460_run : box36647_5_gram459_left.bind (run row36647Orientation.signs 12 0x9264425121a94296a964a45292a14296915492a1a9649564) = box36647_5_gram460_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9264425121a94296a964a45292a14296915492a1a9649564 box36647_5_gram460_run0_eq (box36647_5_gram460_run8_eq)

def box36647_5_gram460 : Tree 11 := .close 12 0x9264425121a94296a964a45292a14296915492a1a9649564
private theorem box36647_5_gram460_checked : box36647_5_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram459_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram460_run (by decide +kernel)

private def box36647_5_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram459_right.bind (run row36647Orientation.signs 8 0x726476424251429721767694619471547462))).map Grid.toRows)
private def box36647_5_gram461_run0 : Option (Grid 11) := box36647_5_gram461_run0Rows.map Grid.ofRows
private theorem box36647_5_gram461_run0_eq : (box36647_5_gram459_right.bind (run row36647Orientation.signs 8 0x726476424251429721767694619471547462)) = box36647_5_gram461_run0 := by decide +kernel

private def box36647_5_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram461_run0.bind (run row36647Orientation.signs 1 0x7264))).map Grid.toRows)
private def box36647_5_gram461_run8 : Option (Grid 11) := box36647_5_gram461_run8Rows.map Grid.ofRows
private theorem box36647_5_gram461_run8_eq : (box36647_5_gram461_run0.bind (run row36647Orientation.signs 1 0x7264)) = box36647_5_gram461_run8 := by decide +kernel

private theorem box36647_5_gram461_run : box36647_5_gram459_right.bind (run row36647Orientation.signs 9 0x726476424251429721767694619471547462) = box36647_5_gram461_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x726476424251429721767694619471547462 box36647_5_gram461_run0_eq (box36647_5_gram461_run8_eq)

def box36647_5_gram461 : Tree 11 := .close 9 0x726476424251429721767694619471547462
private theorem box36647_5_gram461_checked : box36647_5_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram459_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram461_run (by decide +kernel)

def box36647_5_gram459 : Tree 11 := .split 2 0x91544251 4 6 (-120189499548354) box36647_5_gram460 box36647_5_gram461
private theorem box36647_5_gram459_checked : box36647_5_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram458_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram459_run box36647_5_gram459_left_eq box36647_5_gram459_right_eq box36647_5_gram460_checked box36647_5_gram461_checked

private def box36647_5_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram458_right.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a9429661949154956292a1a9649154a4517451))).map Grid.toRows)
private def box36647_5_gram462_run0 : Option (Grid 11) := box36647_5_gram462_run0Rows.map Grid.ofRows
private theorem box36647_5_gram462_run0_eq : (box36647_5_gram458_right.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a9429661949154956292a1a9649154a4517451)) = box36647_5_gram462_run0 := by decide +kernel

private def box36647_5_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram462_run0.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a94296))).map Grid.toRows)
private def box36647_5_gram462_run8 : Option (Grid 11) := box36647_5_gram462_run8Rows.map Grid.ofRows
private theorem box36647_5_gram462_run8_eq : (box36647_5_gram462_run0.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a94296)) = box36647_5_gram462_run8 := by decide +kernel

private def box36647_5_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram462_run8.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a49154))).map Grid.toRows)
private def box36647_5_gram462_run16 : Option (Grid 11) := box36647_5_gram462_run16Rows.map Grid.ofRows
private theorem box36647_5_gram462_run16_eq : (box36647_5_gram462_run8.bind (run row36647Orientation.signs 8 0x42514296927692a47694a26421547462a452a9614251429621a49154)) = box36647_5_gram462_run16 := by decide +kernel

private def box36647_5_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram462_run16.bind (run row36647Orientation.signs 6 0x42514296927692a47694a264))).map Grid.toRows)
private def box36647_5_gram462_run24 : Option (Grid 11) := box36647_5_gram462_run24Rows.map Grid.ofRows
private theorem box36647_5_gram462_run24_eq : (box36647_5_gram462_run16.bind (run row36647Orientation.signs 6 0x42514296927692a47694a264)) = box36647_5_gram462_run24 := by decide +kernel

private theorem box36647_5_gram462_run : box36647_5_gram458_right.bind (run row36647Orientation.signs 30 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a9429661949154956292a1a9649154a4517451) = box36647_5_gram462_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a9429661949154956292a1a9649154a4517451 box36647_5_gram462_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a94296 box36647_5_gram462_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x42514296927692a47694a26421547462a452a9614251429621a49154 box36647_5_gram462_run16_eq (box36647_5_gram462_run24_eq)))

def box36647_5_gram462 : Tree 11 := .close 30 0x42514296927692a47694a26421547462a452a9614251429621a491549562a452615292a1a961425121a9429661949154956292a1a9649154a4517451
private theorem box36647_5_gram462_checked : box36647_5_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram458_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram462_run (by decide +kernel)

def box36647_5_gram458 : Tree 11 := .split 14 0x615221505062605250626052745171a2506295a6927642a5a2657652 4 5 (120189499548353) box36647_5_gram459 box36647_5_gram462
private theorem box36647_5_gram458_checked : box36647_5_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram448_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram458_run box36647_5_gram458_left_eq box36647_5_gram458_right_eq box36647_5_gram459_checked box36647_5_gram462_checked

def box36647_5_gram448 : Tree 11 := .split 0 0x0 5 6 (145725307807677) box36647_5_gram449 box36647_5_gram458
theorem box36647_5_gram448_checked : box36647_5_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram420_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram448_run box36647_5_gram448_left_eq box36647_5_gram448_right_eq box36647_5_gram449_checked box36647_5_gram458_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
