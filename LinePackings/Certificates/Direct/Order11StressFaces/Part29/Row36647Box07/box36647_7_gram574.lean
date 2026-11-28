module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram574_run : box36647_7_gram412_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram412_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram412_right

private def box36647_7_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_right 0 0 5 6 (96285739566504) false).map Grid.toRows)
private def box36647_7_gram574_left : Option (Grid 11) := box36647_7_gram574_leftRows.map Grid.ofRows
private theorem box36647_7_gram574_left_eq : splitChild? row36647Orientation.signs box36647_7_gram412_right 0 0 5 6 (96285739566504) false = box36647_7_gram574_left := by decide +kernel

private def box36647_7_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram412_right 0 0 5 6 (96285739566504) true).map Grid.toRows)
private def box36647_7_gram574_right : Option (Grid 11) := box36647_7_gram574_rightRows.map Grid.ofRows
private theorem box36647_7_gram574_right_eq : splitChild? row36647Orientation.signs box36647_7_gram412_right 0 0 5 6 (96285739566504) true = box36647_7_gram574_right := by decide +kernel

private def box36647_7_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram574_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_7_gram575_run0 : Option (Grid 11) := box36647_7_gram575_run0Rows.map Grid.ofRows
private theorem box36647_7_gram575_run0_eq : (box36647_7_gram574_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_7_gram575_run0 := by decide +kernel

private theorem box36647_7_gram575_run : box36647_7_gram574_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_7_gram575_run0 :=
  box36647_7_gram575_run0_eq

private def box36647_7_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram575_run0 0 0 4 5 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram575_left : Option (Grid 11) := box36647_7_gram575_leftRows.map Grid.ofRows
private theorem box36647_7_gram575_left_eq : splitChild? row36647Orientation.signs box36647_7_gram575_run0 0 0 4 5 (146971197012409) false = box36647_7_gram575_left := by decide +kernel

private def box36647_7_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram575_run0 0 0 4 5 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram575_right : Option (Grid 11) := box36647_7_gram575_rightRows.map Grid.ofRows
private theorem box36647_7_gram575_right_eq : splitChild? row36647Orientation.signs box36647_7_gram575_run0 0 0 4 5 (146971197012409) true = box36647_7_gram575_right := by decide +kernel

private def box36647_7_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram575_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_7_gram576_run0 : Option (Grid 11) := box36647_7_gram576_run0Rows.map Grid.ofRows
private theorem box36647_7_gram576_run0_eq : (box36647_7_gram575_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_7_gram576_run0 := by decide +kernel

private theorem box36647_7_gram576_run : box36647_7_gram575_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_7_gram576_run0 :=
  box36647_7_gram576_run0_eq

private def box36647_7_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram576_run0 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram576_left : Option (Grid 11) := box36647_7_gram576_leftRows.map Grid.ofRows
private theorem box36647_7_gram576_left_eq : splitChild? row36647Orientation.signs box36647_7_gram576_run0 0 0 4 6 (-45600282120600) false = box36647_7_gram576_left := by decide +kernel

private def box36647_7_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram576_run0 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram576_right : Option (Grid 11) := box36647_7_gram576_rightRows.map Grid.ofRows
private theorem box36647_7_gram576_right_eq : splitChild? row36647Orientation.signs box36647_7_gram576_run0 0 0 4 6 (-45600282120600) true = box36647_7_gram576_right := by decide +kernel

private def box36647_7_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram576_left.bind (run row36647Orientation.signs 8 0x426565a4a4626542425142a621a66194))).map Grid.toRows)
private def box36647_7_gram577_run0 : Option (Grid 11) := box36647_7_gram577_run0Rows.map Grid.ofRows
private theorem box36647_7_gram577_run0_eq : (box36647_7_gram576_left.bind (run row36647Orientation.signs 8 0x426565a4a4626542425142a621a66194)) = box36647_7_gram577_run0 := by decide +kernel

private theorem box36647_7_gram577_run : box36647_7_gram576_left.bind (run row36647Orientation.signs 8 0x426565a4a4626542425142a621a66194) = box36647_7_gram577_run0 :=
  box36647_7_gram577_run0_eq

def box36647_7_gram577 : Tree 11 := .close 8 0x426565a4a4626542425142a621a66194
private theorem box36647_7_gram577_checked : box36647_7_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram576_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram577_run (by decide +kernel)

private def box36647_7_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram576_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541))).map Grid.toRows)
private def box36647_7_gram578_run0 : Option (Grid 11) := box36647_7_gram578_run0Rows.map Grid.ofRows
private theorem box36647_7_gram578_run0_eq : (box36647_7_gram576_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541)) = box36647_7_gram578_run0 := by decide +kernel

private theorem box36647_7_gram578_run : box36647_7_gram576_right.bind (run row36647Orientation.signs 4 0x42a6a46542656541) = box36647_7_gram578_run0 :=
  box36647_7_gram578_run0_eq

def box36647_7_gram578 : Tree 11 := .close 4 0x42a6a46542656541
private theorem box36647_7_gram578_checked : box36647_7_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram576_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram578_run (by decide +kernel)

def box36647_7_gram576 : Tree 11 := .split 4 0x425121a661949154 4 6 (-45600282120600) box36647_7_gram577 box36647_7_gram578
private theorem box36647_7_gram576_checked : box36647_7_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram575_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram576_run box36647_7_gram576_left_eq box36647_7_gram576_right_eq box36647_7_gram577_checked box36647_7_gram578_checked

private def box36647_7_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram575_right.bind (run row36647Orientation.signs 8 0x42515041215061949154405195415041915440519541504142a69154a451405195415041))).map Grid.toRows)
private def box36647_7_gram579_run0 : Option (Grid 11) := box36647_7_gram579_run0Rows.map Grid.ofRows
private theorem box36647_7_gram579_run0_eq : (box36647_7_gram575_right.bind (run row36647Orientation.signs 8 0x42515041215061949154405195415041915440519541504142a69154a451405195415041)) = box36647_7_gram579_run0 := by decide +kernel

private def box36647_7_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram579_run0.bind (run row36647Orientation.signs 8 0x4251504121506194915440519541504191544051))).map Grid.toRows)
private def box36647_7_gram579_run8 : Option (Grid 11) := box36647_7_gram579_run8Rows.map Grid.ofRows
private theorem box36647_7_gram579_run8_eq : (box36647_7_gram579_run0.bind (run row36647Orientation.signs 8 0x4251504121506194915440519541504191544051)) = box36647_7_gram579_run8 := by decide +kernel

private def box36647_7_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram579_run8.bind (run row36647Orientation.signs 2 0x42515041))).map Grid.toRows)
private def box36647_7_gram579_run16 : Option (Grid 11) := box36647_7_gram579_run16Rows.map Grid.ofRows
private theorem box36647_7_gram579_run16_eq : (box36647_7_gram579_run8.bind (run row36647Orientation.signs 2 0x42515041)) = box36647_7_gram579_run16 := by decide +kernel

private theorem box36647_7_gram579_run : box36647_7_gram575_right.bind (run row36647Orientation.signs 18 0x42515041215061949154405195415041915440519541504142a69154a451405195415041) = box36647_7_gram579_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42515041215061949154405195415041915440519541504142a69154a451405195415041 box36647_7_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4251504121506194915440519541504191544051 box36647_7_gram579_run8_eq (box36647_7_gram579_run16_eq))

private def box36647_7_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram579_run16 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram579_left : Option (Grid 11) := box36647_7_gram579_leftRows.map Grid.ofRows
private theorem box36647_7_gram579_left_eq : splitChild? row36647Orientation.signs box36647_7_gram579_run16 0 0 4 6 (-45600282120600) false = box36647_7_gram579_left := by decide +kernel

private def box36647_7_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram579_run16 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram579_right : Option (Grid 11) := box36647_7_gram579_rightRows.map Grid.ofRows
private theorem box36647_7_gram579_right_eq : splitChild? row36647Orientation.signs box36647_7_gram579_run16 0 0 4 6 (-45600282120600) true = box36647_7_gram579_right := by decide +kernel

private def box36647_7_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram579_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_7_gram580_run0 : Option (Grid 11) := box36647_7_gram580_run0Rows.map Grid.ofRows
private theorem box36647_7_gram580_run0_eq : (box36647_7_gram579_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_7_gram580_run0 := by decide +kernel

private theorem box36647_7_gram580_run : box36647_7_gram579_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_7_gram580_run0 :=
  box36647_7_gram580_run0_eq

private def box36647_7_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram580_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram580_left : Option (Grid 11) := box36647_7_gram580_leftRows.map Grid.ofRows
private theorem box36647_7_gram580_left_eq : splitChild? row36647Orientation.signs box36647_7_gram580_run0 0 0 5 6 (45600282120599) false = box36647_7_gram580_left := by decide +kernel

private def box36647_7_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram580_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram580_right : Option (Grid 11) := box36647_7_gram580_rightRows.map Grid.ofRows
private theorem box36647_7_gram580_right_eq : splitChild? row36647Orientation.signs box36647_7_gram580_run0 0 0 5 6 (45600282120599) true = box36647_7_gram580_right := by decide +kernel

private def box36647_7_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram580_left.bind (run row36647Orientation.signs 4 0x61949164615461a5))).map Grid.toRows)
private def box36647_7_gram581_run0 : Option (Grid 11) := box36647_7_gram581_run0Rows.map Grid.ofRows
private theorem box36647_7_gram581_run0_eq : (box36647_7_gram580_left.bind (run row36647Orientation.signs 4 0x61949164615461a5)) = box36647_7_gram581_run0 := by decide +kernel

private theorem box36647_7_gram581_run : box36647_7_gram580_left.bind (run row36647Orientation.signs 4 0x61949164615461a5) = box36647_7_gram581_run0 :=
  box36647_7_gram581_run0_eq

def box36647_7_gram581 : Tree 11 := .close 4 0x61949164615461a5
private theorem box36647_7_gram581_checked : box36647_7_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram580_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram581_run (by decide +kernel)

private def box36647_7_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram580_right.bind (run row36647Orientation.signs 4 0x5042425140512150))).map Grid.toRows)
private def box36647_7_gram582_run0 : Option (Grid 11) := box36647_7_gram582_run0Rows.map Grid.ofRows
private theorem box36647_7_gram582_run0_eq : (box36647_7_gram580_right.bind (run row36647Orientation.signs 4 0x5042425140512150)) = box36647_7_gram582_run0 := by decide +kernel

private theorem box36647_7_gram582_run : box36647_7_gram580_right.bind (run row36647Orientation.signs 4 0x5042425140512150) = box36647_7_gram582_run0 :=
  box36647_7_gram582_run0_eq

private def box36647_7_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram582_run0 0 0 4 5 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram582_left : Option (Grid 11) := box36647_7_gram582_leftRows.map Grid.ofRows
private theorem box36647_7_gram582_left_eq : splitChild? row36647Orientation.signs box36647_7_gram582_run0 0 0 4 5 (172313925735362) false = box36647_7_gram582_left := by decide +kernel

private def box36647_7_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram582_run0 0 0 4 5 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram582_right : Option (Grid 11) := box36647_7_gram582_rightRows.map Grid.ofRows
private theorem box36647_7_gram582_right_eq : splitChild? row36647Orientation.signs box36647_7_gram582_run0 0 0 4 5 (172313925735362) true = box36647_7_gram582_right := by decide +kernel

private def box36647_7_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram582_left.bind (run row36647Orientation.signs 3 0x654242512150))).map Grid.toRows)
private def box36647_7_gram583_run0 : Option (Grid 11) := box36647_7_gram583_run0Rows.map Grid.ofRows
private theorem box36647_7_gram583_run0_eq : (box36647_7_gram582_left.bind (run row36647Orientation.signs 3 0x654242512150)) = box36647_7_gram583_run0 := by decide +kernel

private theorem box36647_7_gram583_run : box36647_7_gram582_left.bind (run row36647Orientation.signs 3 0x654242512150) = box36647_7_gram583_run0 :=
  box36647_7_gram583_run0_eq

def box36647_7_gram583 : Tree 11 := .close 3 0x654242512150
private theorem box36647_7_gram583_checked : box36647_7_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram582_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram583_run (by decide +kernel)

private def box36647_7_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram582_right.bind (run row36647Orientation.signs 7 0x41a661a4619491546152a4519541))).map Grid.toRows)
private def box36647_7_gram584_run0 : Option (Grid 11) := box36647_7_gram584_run0Rows.map Grid.ofRows
private theorem box36647_7_gram584_run0_eq : (box36647_7_gram582_right.bind (run row36647Orientation.signs 7 0x41a661a4619491546152a4519541)) = box36647_7_gram584_run0 := by decide +kernel

private theorem box36647_7_gram584_run : box36647_7_gram582_right.bind (run row36647Orientation.signs 7 0x41a661a4619491546152a4519541) = box36647_7_gram584_run0 :=
  box36647_7_gram584_run0_eq

def box36647_7_gram584 : Tree 11 := .close 7 0x41a661a4619491546152a4519541
private theorem box36647_7_gram584_checked : box36647_7_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram582_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram584_run (by decide +kernel)

def box36647_7_gram582 : Tree 11 := .split 4 0x5042425140512150 4 5 (172313925735362) box36647_7_gram583 box36647_7_gram584
private theorem box36647_7_gram582_checked : box36647_7_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram580_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram582_run box36647_7_gram582_left_eq box36647_7_gram582_right_eq box36647_7_gram583_checked box36647_7_gram584_checked

def box36647_7_gram580 : Tree 11 := .split 1 0x42a6 5 6 (45600282120599) box36647_7_gram581 box36647_7_gram582
private theorem box36647_7_gram580_checked : box36647_7_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram579_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram580_run box36647_7_gram580_left_eq box36647_7_gram580_right_eq box36647_7_gram581_checked box36647_7_gram582_checked

private def box36647_7_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram579_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541))).map Grid.toRows)
private def box36647_7_gram585_run0 : Option (Grid 11) := box36647_7_gram585_run0Rows.map Grid.ofRows
private theorem box36647_7_gram585_run0_eq : (box36647_7_gram579_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541)) = box36647_7_gram585_run0 := by decide +kernel

private theorem box36647_7_gram585_run : box36647_7_gram579_right.bind (run row36647Orientation.signs 7 0x654154a661a46194a46261526541) = box36647_7_gram585_run0 :=
  box36647_7_gram585_run0_eq

def box36647_7_gram585 : Tree 11 := .close 7 0x654154a661a46194a46261526541
private theorem box36647_7_gram585_checked : box36647_7_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram579_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram585_run (by decide +kernel)

def box36647_7_gram579 : Tree 11 := .split 18 0x42515041215061949154405195415041915440519541504142a69154a451405195415041 4 6 (-45600282120600) box36647_7_gram580 box36647_7_gram585
private theorem box36647_7_gram579_checked : box36647_7_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram575_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram579_run box36647_7_gram579_left_eq box36647_7_gram579_right_eq box36647_7_gram580_checked box36647_7_gram585_checked

def box36647_7_gram575 : Tree 11 := .split 2 0x61a5a265 4 5 (146971197012409) box36647_7_gram576 box36647_7_gram579
private theorem box36647_7_gram575_checked : box36647_7_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram574_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram575_run box36647_7_gram575_left_eq box36647_7_gram575_right_eq box36647_7_gram576_checked box36647_7_gram579_checked

private theorem box36647_7_gram586_run : box36647_7_gram574_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram574_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram574_right

private def box36647_7_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram574_right 0 0 4 5 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram586_left : Option (Grid 11) := box36647_7_gram586_leftRows.map Grid.ofRows
private theorem box36647_7_gram586_left_eq : splitChild? row36647Orientation.signs box36647_7_gram574_right 0 0 4 5 (146971197012409) false = box36647_7_gram586_left := by decide +kernel

private def box36647_7_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram574_right 0 0 4 5 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram586_right : Option (Grid 11) := box36647_7_gram586_rightRows.map Grid.ofRows
private theorem box36647_7_gram586_right_eq : splitChild? row36647Orientation.signs box36647_7_gram574_right 0 0 4 5 (146971197012409) true = box36647_7_gram586_right := by decide +kernel

private theorem box36647_7_gram587_run : box36647_7_gram586_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram586_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram586_left

private def box36647_7_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram586_left 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram587_left : Option (Grid 11) := box36647_7_gram587_leftRows.map Grid.ofRows
private theorem box36647_7_gram587_left_eq : splitChild? row36647Orientation.signs box36647_7_gram586_left 0 0 4 6 (-45600282120600) false = box36647_7_gram587_left := by decide +kernel

private def box36647_7_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram586_left 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram587_right : Option (Grid 11) := box36647_7_gram587_rightRows.map Grid.ofRows
private theorem box36647_7_gram587_right_eq : splitChild? row36647Orientation.signs box36647_7_gram586_left 0 0 4 6 (-45600282120600) true = box36647_7_gram587_right := by decide +kernel

private def box36647_7_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram587_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_7_gram588_run0 : Option (Grid 11) := box36647_7_gram588_run0Rows.map Grid.ofRows
private theorem box36647_7_gram588_run0_eq : (box36647_7_gram587_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_7_gram588_run0 := by decide +kernel

private theorem box36647_7_gram588_run : box36647_7_gram587_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_7_gram588_run0 :=
  box36647_7_gram588_run0_eq

private def box36647_7_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram588_run0 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram588_left : Option (Grid 11) := box36647_7_gram588_leftRows.map Grid.ofRows
private theorem box36647_7_gram588_left_eq : splitChild? row36647Orientation.signs box36647_7_gram588_run0 0 0 5 6 (146971197012409) false = box36647_7_gram588_left := by decide +kernel

private def box36647_7_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram588_run0 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram588_right : Option (Grid 11) := box36647_7_gram588_rightRows.map Grid.ofRows
private theorem box36647_7_gram588_right_eq : splitChild? row36647Orientation.signs box36647_7_gram588_run0 0 0 5 6 (146971197012409) true = box36647_7_gram588_right := by decide +kernel

private def box36647_7_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram588_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265))).map Grid.toRows)
private def box36647_7_gram589_run0 : Option (Grid 11) := box36647_7_gram589_run0Rows.map Grid.ofRows
private theorem box36647_7_gram589_run0_eq : (box36647_7_gram588_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265)) = box36647_7_gram589_run0 := by decide +kernel

private theorem box36647_7_gram589_run : box36647_7_gram588_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265) = box36647_7_gram589_run0 :=
  box36647_7_gram589_run0_eq

private def box36647_7_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram589_run0 0 0 4 5 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram589_left : Option (Grid 11) := box36647_7_gram589_leftRows.map Grid.ofRows
private theorem box36647_7_gram589_left_eq : splitChild? row36647Orientation.signs box36647_7_gram589_run0 0 0 4 5 (121628468289456) false = box36647_7_gram589_left := by decide +kernel

private def box36647_7_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram589_run0 0 0 4 5 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram589_right : Option (Grid 11) := box36647_7_gram589_rightRows.map Grid.ofRows
private theorem box36647_7_gram589_right_eq : splitChild? row36647Orientation.signs box36647_7_gram589_run0 0 0 4 5 (121628468289456) true = box36647_7_gram589_right := by decide +kernel

private def box36647_7_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram589_left.bind (run row36647Orientation.signs 3 0x426565424251))).map Grid.toRows)
private def box36647_7_gram590_run0 : Option (Grid 11) := box36647_7_gram590_run0Rows.map Grid.ofRows
private theorem box36647_7_gram590_run0_eq : (box36647_7_gram589_left.bind (run row36647Orientation.signs 3 0x426565424251)) = box36647_7_gram590_run0 := by decide +kernel

private theorem box36647_7_gram590_run : box36647_7_gram589_left.bind (run row36647Orientation.signs 3 0x426565424251) = box36647_7_gram590_run0 :=
  box36647_7_gram590_run0_eq

def box36647_7_gram590 : Tree 11 := .close 3 0x426565424251
private theorem box36647_7_gram590_checked : box36647_7_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram589_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram590_run (by decide +kernel)

private def box36647_7_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram589_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451))).map Grid.toRows)
private def box36647_7_gram591_run0 : Option (Grid 11) := box36647_7_gram591_run0Rows.map Grid.ofRows
private theorem box36647_7_gram591_run0_eq : (box36647_7_gram589_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451)) = box36647_7_gram591_run0 := by decide +kernel

private theorem box36647_7_gram591_run : box36647_7_gram589_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451) = box36647_7_gram591_run0 :=
  box36647_7_gram591_run0_eq

def box36647_7_gram591 : Tree 11 := .close 7 0x6542425142a621a661949154a451
private theorem box36647_7_gram591_checked : box36647_7_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram589_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram591_run (by decide +kernel)

def box36647_7_gram589 : Tree 11 := .split 5 0x21a6615242a621a5a265 4 5 (121628468289456) box36647_7_gram590 box36647_7_gram591
private theorem box36647_7_gram589_checked : box36647_7_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram588_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram589_run box36647_7_gram589_left_eq box36647_7_gram589_right_eq box36647_7_gram590_checked box36647_7_gram591_checked

private def box36647_7_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram588_right.bind (run row36647Orientation.signs 8 0x42514276217676946194915471546472746261524251215042967694957492746472746250626052425121504297769474625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_7_gram592_run0 : Option (Grid 11) := box36647_7_gram592_run0Rows.map Grid.ofRows
private theorem box36647_7_gram592_run0_eq : (box36647_7_gram588_right.bind (run row36647Orientation.signs 8 0x42514276217676946194915471546472746261524251215042967694957492746472746250626052425121504297769474625062605242514296927621a5a265506276526052)) = box36647_7_gram592_run0 := by decide +kernel

private def box36647_7_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram592_run0.bind (run row36647Orientation.signs 8 0x425142762176769461949154715464727462615242512150429676949574927464727462506260524251215042977694746250626052))).map Grid.toRows)
private def box36647_7_gram592_run8 : Option (Grid 11) := box36647_7_gram592_run8Rows.map Grid.ofRows
private theorem box36647_7_gram592_run8_eq : (box36647_7_gram592_run0.bind (run row36647Orientation.signs 8 0x425142762176769461949154715464727462615242512150429676949574927464727462506260524251215042977694746250626052)) = box36647_7_gram592_run8 := by decide +kernel

private def box36647_7_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram592_run8.bind (run row36647Orientation.signs 8 0x4251427621767694619491547154647274626152425121504296769495749274647274625062))).map Grid.toRows)
private def box36647_7_gram592_run16 : Option (Grid 11) := box36647_7_gram592_run16Rows.map Grid.ofRows
private theorem box36647_7_gram592_run16_eq : (box36647_7_gram592_run8.bind (run row36647Orientation.signs 8 0x4251427621767694619491547154647274626152425121504296769495749274647274625062)) = box36647_7_gram592_run16 := by decide +kernel

private def box36647_7_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram592_run16.bind (run row36647Orientation.signs 8 0x42514276217676946194915471546472746261524251))).map Grid.toRows)
private def box36647_7_gram592_run24 : Option (Grid 11) := box36647_7_gram592_run24Rows.map Grid.ofRows
private theorem box36647_7_gram592_run24_eq : (box36647_7_gram592_run16.bind (run row36647Orientation.signs 8 0x42514276217676946194915471546472746261524251)) = box36647_7_gram592_run24 := by decide +kernel

private def box36647_7_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram592_run24.bind (run row36647Orientation.signs 3 0x425142762176))).map Grid.toRows)
private def box36647_7_gram592_run32 : Option (Grid 11) := box36647_7_gram592_run32Rows.map Grid.ofRows
private theorem box36647_7_gram592_run32_eq : (box36647_7_gram592_run24.bind (run row36647Orientation.signs 3 0x425142762176)) = box36647_7_gram592_run32 := by decide +kernel

private theorem box36647_7_gram592_run : box36647_7_gram588_right.bind (run row36647Orientation.signs 35 0x42514276217676946194915471546472746261524251215042967694957492746472746250626052425121504297769474625062605242514296927621a5a265506276526052) = box36647_7_gram592_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x42514276217676946194915471546472746261524251215042967694957492746472746250626052425121504297769474625062605242514296927621a5a265506276526052 box36647_7_gram592_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x425142762176769461949154715464727462615242512150429676949574927464727462506260524251215042977694746250626052 box36647_7_gram592_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x4251427621767694619491547154647274626152425121504296769495749274647274625062 box36647_7_gram592_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x42514276217676946194915471546472746261524251 box36647_7_gram592_run24_eq (box36647_7_gram592_run32_eq))))

def box36647_7_gram592 : Tree 11 := .close 35 0x42514276217676946194915471546472746261524251215042967694957492746472746250626052425121504297769474625062605242514296927621a5a265506276526052
private theorem box36647_7_gram592_checked : box36647_7_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram588_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram592_run (by decide +kernel)

def box36647_7_gram588 : Tree 11 := .split 3 0x619491549564 5 6 (146971197012409) box36647_7_gram589 box36647_7_gram592
private theorem box36647_7_gram588_checked : box36647_7_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram587_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram588_run box36647_7_gram588_left_eq box36647_7_gram588_right_eq box36647_7_gram589_checked box36647_7_gram592_checked

private theorem box36647_7_gram593_run : box36647_7_gram587_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram587_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram587_right

private def box36647_7_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram587_right 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram593_left : Option (Grid 11) := box36647_7_gram593_leftRows.map Grid.ofRows
private theorem box36647_7_gram593_left_eq : splitChild? row36647Orientation.signs box36647_7_gram587_right 0 0 5 6 (146971197012409) false = box36647_7_gram593_left := by decide +kernel

private def box36647_7_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram587_right 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram593_right : Option (Grid 11) := box36647_7_gram593_rightRows.map Grid.ofRows
private theorem box36647_7_gram593_right_eq : splitChild? row36647Orientation.signs box36647_7_gram587_right 0 0 5 6 (146971197012409) true = box36647_7_gram593_right := by decide +kernel

private def box36647_7_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram593_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265))).map Grid.toRows)
private def box36647_7_gram594_run0 : Option (Grid 11) := box36647_7_gram594_run0Rows.map Grid.ofRows
private theorem box36647_7_gram594_run0_eq : (box36647_7_gram593_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265)) = box36647_7_gram594_run0 := by decide +kernel

private theorem box36647_7_gram594_run : box36647_7_gram593_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265) = box36647_7_gram594_run0 :=
  box36647_7_gram594_run0_eq

def box36647_7_gram594 : Tree 11 := .close 4 0x6452425142a6a265
private theorem box36647_7_gram594_checked : box36647_7_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram593_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram594_run (by decide +kernel)

private def box36647_7_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram593_right.bind (run row36647Orientation.signs 8 0x4296927664727642425142a621a5a2657652))).map Grid.toRows)
private def box36647_7_gram595_run0 : Option (Grid 11) := box36647_7_gram595_run0Rows.map Grid.ofRows
private theorem box36647_7_gram595_run0_eq : (box36647_7_gram593_right.bind (run row36647Orientation.signs 8 0x4296927664727642425142a621a5a2657652)) = box36647_7_gram595_run0 := by decide +kernel

private def box36647_7_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram595_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_7_gram595_run8 : Option (Grid 11) := box36647_7_gram595_run8Rows.map Grid.ofRows
private theorem box36647_7_gram595_run8_eq : (box36647_7_gram595_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_7_gram595_run8 := by decide +kernel

private theorem box36647_7_gram595_run : box36647_7_gram593_right.bind (run row36647Orientation.signs 9 0x4296927664727642425142a621a5a2657652) = box36647_7_gram595_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296927664727642425142a621a5a2657652 box36647_7_gram595_run0_eq (box36647_7_gram595_run8_eq)

def box36647_7_gram595 : Tree 11 := .close 9 0x4296927664727642425142a621a5a2657652
private theorem box36647_7_gram595_checked : box36647_7_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram593_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram595_run (by decide +kernel)

def box36647_7_gram593 : Tree 11 := .split 0 0x0 5 6 (146971197012409) box36647_7_gram594 box36647_7_gram595
private theorem box36647_7_gram593_checked : box36647_7_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram587_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram593_run box36647_7_gram593_left_eq box36647_7_gram593_right_eq box36647_7_gram594_checked box36647_7_gram595_checked

def box36647_7_gram587 : Tree 11 := .split 0 0x0 4 6 (-45600282120600) box36647_7_gram588 box36647_7_gram593
private theorem box36647_7_gram587_checked : box36647_7_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram586_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram587_run box36647_7_gram587_left_eq box36647_7_gram587_right_eq box36647_7_gram588_checked box36647_7_gram593_checked

private def box36647_7_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram586_right.bind (run row36647Orientation.signs 8 0x74514251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_7_gram596_run0 : Option (Grid 11) := box36647_7_gram596_run0Rows.map Grid.ofRows
private theorem box36647_7_gram596_run0_eq : (box36647_7_gram586_right.bind (run row36647Orientation.signs 8 0x74514251215050414051504140515041a4514051)) = box36647_7_gram596_run0 := by decide +kernel

private def box36647_7_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram596_run0.bind (run row36647Orientation.signs 2 0x74514251))).map Grid.toRows)
private def box36647_7_gram596_run8 : Option (Grid 11) := box36647_7_gram596_run8Rows.map Grid.ofRows
private theorem box36647_7_gram596_run8_eq : (box36647_7_gram596_run0.bind (run row36647Orientation.signs 2 0x74514251)) = box36647_7_gram596_run8 := by decide +kernel

private theorem box36647_7_gram596_run : box36647_7_gram586_right.bind (run row36647Orientation.signs 10 0x74514251215050414051504140515041a4514051) = box36647_7_gram596_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x74514251215050414051504140515041a4514051 box36647_7_gram596_run0_eq (box36647_7_gram596_run8_eq)

private def box36647_7_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram596_run8 0 0 4 6 (-45600282120600) false).map Grid.toRows)
private def box36647_7_gram596_left : Option (Grid 11) := box36647_7_gram596_leftRows.map Grid.ofRows
private theorem box36647_7_gram596_left_eq : splitChild? row36647Orientation.signs box36647_7_gram596_run8 0 0 4 6 (-45600282120600) false = box36647_7_gram596_left := by decide +kernel

private def box36647_7_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram596_run8 0 0 4 6 (-45600282120600) true).map Grid.toRows)
private def box36647_7_gram596_right : Option (Grid 11) := box36647_7_gram596_rightRows.map Grid.ofRows
private theorem box36647_7_gram596_right_eq : splitChild? row36647Orientation.signs box36647_7_gram596_run8 0 0 4 6 (-45600282120600) true = box36647_7_gram596_right := by decide +kernel

private theorem box36647_7_gram597_run : box36647_7_gram596_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram596_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram596_left

private def box36647_7_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram596_left 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram597_left : Option (Grid 11) := box36647_7_gram597_leftRows.map Grid.ofRows
private theorem box36647_7_gram597_left_eq : splitChild? row36647Orientation.signs box36647_7_gram596_left 0 0 5 6 (146971197012409) false = box36647_7_gram597_left := by decide +kernel

private def box36647_7_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram596_left 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram597_right : Option (Grid 11) := box36647_7_gram597_rightRows.map Grid.ofRows
private theorem box36647_7_gram597_right_eq : splitChild? row36647Orientation.signs box36647_7_gram596_left 0 0 5 6 (146971197012409) true = box36647_7_gram597_right := by decide +kernel

private def box36647_7_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram597_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_7_gram598_run0 : Option (Grid 11) := box36647_7_gram598_run0Rows.map Grid.ofRows
private theorem box36647_7_gram598_run0_eq : (box36647_7_gram597_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_7_gram598_run0 := by decide +kernel

private theorem box36647_7_gram598_run : box36647_7_gram597_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_7_gram598_run0 :=
  box36647_7_gram598_run0_eq

private def box36647_7_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram598_run0 0 0 4 5 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram598_left : Option (Grid 11) := box36647_7_gram598_leftRows.map Grid.ofRows
private theorem box36647_7_gram598_left_eq : splitChild? row36647Orientation.signs box36647_7_gram598_run0 0 0 4 5 (172313925735362) false = box36647_7_gram598_left := by decide +kernel

private def box36647_7_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram598_run0 0 0 4 5 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram598_right : Option (Grid 11) := box36647_7_gram598_rightRows.map Grid.ofRows
private theorem box36647_7_gram598_right_eq : splitChild? row36647Orientation.signs box36647_7_gram598_run0 0 0 4 5 (172313925735362) true = box36647_7_gram598_right := by decide +kernel

private def box36647_7_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram598_left.bind (run row36647Orientation.signs 8 0x64a1a461a42121a46194a26491544251))).map Grid.toRows)
private def box36647_7_gram599_run0 : Option (Grid 11) := box36647_7_gram599_run0Rows.map Grid.ofRows
private theorem box36647_7_gram599_run0_eq : (box36647_7_gram598_left.bind (run row36647Orientation.signs 8 0x64a1a461a42121a46194a26491544251)) = box36647_7_gram599_run0 := by decide +kernel

private theorem box36647_7_gram599_run : box36647_7_gram598_left.bind (run row36647Orientation.signs 8 0x64a1a461a42121a46194a26491544251) = box36647_7_gram599_run0 :=
  box36647_7_gram599_run0_eq

def box36647_7_gram599 : Tree 11 := .close 8 0x64a1a461a42121a46194a26491544251
private theorem box36647_7_gram599_checked : box36647_7_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram598_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram599_run (by decide +kernel)

private def box36647_7_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram598_right.bind (run row36647Orientation.signs 8 0x5261652121a661a461949154a4519541))).map Grid.toRows)
private def box36647_7_gram600_run0 : Option (Grid 11) := box36647_7_gram600_run0Rows.map Grid.ofRows
private theorem box36647_7_gram600_run0_eq : (box36647_7_gram598_right.bind (run row36647Orientation.signs 8 0x5261652121a661a461949154a4519541)) = box36647_7_gram600_run0 := by decide +kernel

private theorem box36647_7_gram600_run : box36647_7_gram598_right.bind (run row36647Orientation.signs 8 0x5261652121a661a461949154a4519541) = box36647_7_gram600_run0 :=
  box36647_7_gram600_run0_eq

def box36647_7_gram600 : Tree 11 := .close 8 0x5261652121a661a461949154a4519541
private theorem box36647_7_gram600_checked : box36647_7_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram598_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram600_run (by decide +kernel)

def box36647_7_gram598 : Tree 11 := .split 3 0x42a6a2656152 4 5 (172313925735362) box36647_7_gram599 box36647_7_gram600
private theorem box36647_7_gram598_checked : box36647_7_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram597_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram598_run box36647_7_gram598_left_eq box36647_7_gram598_right_eq box36647_7_gram599_checked box36647_7_gram600_checked

private def box36647_7_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram597_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652))).map Grid.toRows)
private def box36647_7_gram601_run0 : Option (Grid 11) := box36647_7_gram601_run0Rows.map Grid.ofRows
private theorem box36647_7_gram601_run0_eq : (box36647_7_gram597_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652)) = box36647_7_gram601_run0 := by decide +kernel

private theorem box36647_7_gram601_run : box36647_7_gram597_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652) = box36647_7_gram601_run0 :=
  box36647_7_gram601_run0_eq

private def box36647_7_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram601_run0 0 0 4 5 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram601_left : Option (Grid 11) := box36647_7_gram601_leftRows.map Grid.ofRows
private theorem box36647_7_gram601_left_eq : splitChild? row36647Orientation.signs box36647_7_gram601_run0 0 0 4 5 (172313925735362) false = box36647_7_gram601_left := by decide +kernel

private def box36647_7_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram601_run0 0 0 4 5 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram601_right : Option (Grid 11) := box36647_7_gram601_rightRows.map Grid.ofRows
private theorem box36647_7_gram601_right_eq : splitChild? row36647Orientation.signs box36647_7_gram601_run0 0 0 4 5 (172313925735362) true = box36647_7_gram601_right := by decide +kernel

private def box36647_7_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram601_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251))).map Grid.toRows)
private def box36647_7_gram602_run0 : Option (Grid 11) := box36647_7_gram602_run0Rows.map Grid.ofRows
private theorem box36647_7_gram602_run0_eq : (box36647_7_gram601_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251)) = box36647_7_gram602_run0 := by decide +kernel

private def box36647_7_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram602_run0.bind (run row36647Orientation.signs 1 0xa172))).map Grid.toRows)
private def box36647_7_gram602_run8 : Option (Grid 11) := box36647_7_gram602_run8Rows.map Grid.ofRows
private theorem box36647_7_gram602_run8_eq : (box36647_7_gram602_run0.bind (run row36647Orientation.signs 1 0xa172)) = box36647_7_gram602_run8 := by decide +kernel

private theorem box36647_7_gram602_run : box36647_7_gram601_left.bind (run row36647Orientation.signs 9 0xa172a7627642425121a4a264715474624251) = box36647_7_gram602_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa172a7627642425121a4a264715474624251 box36647_7_gram602_run0_eq (box36647_7_gram602_run8_eq)

def box36647_7_gram602 : Tree 11 := .close 9 0xa172a7627642425121a4a264715474624251
private theorem box36647_7_gram602_checked : box36647_7_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram601_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram602_run (by decide +kernel)

private def box36647_7_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram601_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451))).map Grid.toRows)
private def box36647_7_gram603_run0 : Option (Grid 11) := box36647_7_gram603_run0Rows.map Grid.ofRows
private theorem box36647_7_gram603_run0_eq : (box36647_7_gram601_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451)) = box36647_7_gram603_run0 := by decide +kernel

private def box36647_7_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram603_run0.bind (run row36647Orientation.signs 1 0xa264))).map Grid.toRows)
private def box36647_7_gram603_run8 : Option (Grid 11) := box36647_7_gram603_run8Rows.map Grid.ofRows
private theorem box36647_7_gram603_run8_eq : (box36647_7_gram603_run0.bind (run row36647Orientation.signs 1 0xa264)) = box36647_7_gram603_run8 := by decide +kernel

private theorem box36647_7_gram603_run : box36647_7_gram601_right.bind (run row36647Orientation.signs 9 0xa264a254a45242a1a27121a47154a4517451) = box36647_7_gram603_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa264a254a45242a1a27121a47154a4517451 box36647_7_gram603_run0_eq (box36647_7_gram603_run8_eq)

def box36647_7_gram603 : Tree 11 := .close 9 0xa264a254a45242a1a27121a47154a4517451
private theorem box36647_7_gram603_checked : box36647_7_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram601_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram603_run (by decide +kernel)

def box36647_7_gram601 : Tree 11 := .split 5 0x71a2427642a5a2657652 4 5 (172313925735362) box36647_7_gram602 box36647_7_gram603
private theorem box36647_7_gram601_checked : box36647_7_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram597_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram601_run box36647_7_gram601_left_eq box36647_7_gram601_right_eq box36647_7_gram602_checked box36647_7_gram603_checked

def box36647_7_gram597 : Tree 11 := .split 0 0x0 5 6 (146971197012409) box36647_7_gram598 box36647_7_gram601
private theorem box36647_7_gram597_checked : box36647_7_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram596_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram597_run box36647_7_gram597_left_eq box36647_7_gram597_right_eq box36647_7_gram598_checked box36647_7_gram601_checked

private def box36647_7_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram596_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_7_gram604_run0 : Option (Grid 11) := box36647_7_gram604_run0Rows.map Grid.ofRows
private theorem box36647_7_gram604_run0_eq : (box36647_7_gram596_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_7_gram604_run0 := by decide +kernel

private theorem box36647_7_gram604_run : box36647_7_gram596_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_7_gram604_run0 :=
  box36647_7_gram604_run0_eq

private def box36647_7_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram604_run0 0 0 5 6 (146971197012409) false).map Grid.toRows)
private def box36647_7_gram604_left : Option (Grid 11) := box36647_7_gram604_leftRows.map Grid.ofRows
private theorem box36647_7_gram604_left_eq : splitChild? row36647Orientation.signs box36647_7_gram604_run0 0 0 5 6 (146971197012409) false = box36647_7_gram604_left := by decide +kernel

private def box36647_7_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram604_run0 0 0 5 6 (146971197012409) true).map Grid.toRows)
private def box36647_7_gram604_right : Option (Grid 11) := box36647_7_gram604_rightRows.map Grid.ofRows
private theorem box36647_7_gram604_right_eq : splitChild? row36647Orientation.signs box36647_7_gram604_run0 0 0 5 6 (146971197012409) true = box36647_7_gram604_right := by decide +kernel

private def box36647_7_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram604_left.bind (run row36647Orientation.signs 6 0xa0545462a46142a6a2656152))).map Grid.toRows)
private def box36647_7_gram605_run0 : Option (Grid 11) := box36647_7_gram605_run0Rows.map Grid.ofRows
private theorem box36647_7_gram605_run0_eq : (box36647_7_gram604_left.bind (run row36647Orientation.signs 6 0xa0545462a46142a6a2656152)) = box36647_7_gram605_run0 := by decide +kernel

private theorem box36647_7_gram605_run : box36647_7_gram604_left.bind (run row36647Orientation.signs 6 0xa0545462a46142a6a2656152) = box36647_7_gram605_run0 :=
  box36647_7_gram605_run0_eq

def box36647_7_gram605 : Tree 11 := .close 6 0xa0545462a46142a6a2656152
private theorem box36647_7_gram605_checked : box36647_7_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram604_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram605_run (by decide +kernel)

private def box36647_7_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram604_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a264746242a6a2657652))).map Grid.toRows)
private def box36647_7_gram606_run0 : Option (Grid 11) := box36647_7_gram606_run0Rows.map Grid.ofRows
private theorem box36647_7_gram606_run0_eq : (box36647_7_gram604_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a264746242a6a2657652)) = box36647_7_gram606_run0 := by decide +kernel

private def box36647_7_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram606_run0.bind (run row36647Orientation.signs 5 0x76527642654242a14251))).map Grid.toRows)
private def box36647_7_gram606_run8 : Option (Grid 11) := box36647_7_gram606_run8Rows.map Grid.ofRows
private theorem box36647_7_gram606_run8_eq : (box36647_7_gram606_run0.bind (run row36647Orientation.signs 5 0x76527642654242a14251)) = box36647_7_gram606_run8 := by decide +kernel

private theorem box36647_7_gram606_run : box36647_7_gram604_right.bind (run row36647Orientation.signs 13 0x76527642654242a14251427642a521a4a264746242a6a2657652) = box36647_7_gram606_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x76527642654242a14251427642a521a4a264746242a6a2657652 box36647_7_gram606_run0_eq (box36647_7_gram606_run8_eq)

def box36647_7_gram606 : Tree 11 := .close 13 0x76527642654242a14251427642a521a4a264746242a6a2657652
private theorem box36647_7_gram606_checked : box36647_7_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram604_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram606_run (by decide +kernel)

def box36647_7_gram604 : Tree 11 := .split 4 0x6194915495419564 5 6 (146971197012409) box36647_7_gram605 box36647_7_gram606
private theorem box36647_7_gram604_checked : box36647_7_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram596_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram604_run box36647_7_gram604_left_eq box36647_7_gram604_right_eq box36647_7_gram605_checked box36647_7_gram606_checked

def box36647_7_gram596 : Tree 11 := .split 10 0x74514251215050414051504140515041a4514051 4 6 (-45600282120600) box36647_7_gram597 box36647_7_gram604
private theorem box36647_7_gram596_checked : box36647_7_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram586_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram596_run box36647_7_gram596_left_eq box36647_7_gram596_right_eq box36647_7_gram597_checked box36647_7_gram604_checked

def box36647_7_gram586 : Tree 11 := .split 0 0x0 4 5 (146971197012409) box36647_7_gram587 box36647_7_gram596
private theorem box36647_7_gram586_checked : box36647_7_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram574_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram586_run box36647_7_gram586_left_eq box36647_7_gram586_right_eq box36647_7_gram587_checked box36647_7_gram596_checked

def box36647_7_gram574 : Tree 11 := .split 0 0x0 5 6 (96285739566504) box36647_7_gram575 box36647_7_gram586
theorem box36647_7_gram574_checked : box36647_7_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram412_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram574_run box36647_7_gram574_left_eq box36647_7_gram574_right_eq box36647_7_gram575_checked box36647_7_gram586_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
