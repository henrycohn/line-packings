module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_10_gram44_run : box26365_10_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram2_right

private def box26365_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram2_right 0 0 2 4 (-141082769845351) false).map Grid.toRows)
private def box26365_10_gram44_left : Option (Grid 12) := box26365_10_gram44_leftRows.map Grid.ofRows
private theorem box26365_10_gram44_left_eq : splitChild? row26365Orientation.signs box26365_10_gram2_right 0 0 2 4 (-141082769845351) false = box26365_10_gram44_left := by decide +kernel

private def box26365_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram2_right 0 0 2 4 (-141082769845351) true).map Grid.toRows)
private def box26365_10_gram44_right : Option (Grid 12) := box26365_10_gram44_rightRows.map Grid.ofRows
private theorem box26365_10_gram44_right_eq : splitChild? row26365Orientation.signs box26365_10_gram2_right 0 0 2 4 (-141082769845351) true = box26365_10_gram44_right := by decide +kernel

private def box26365_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram44_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram45_run0 : Option (Grid 12) := box26365_10_gram45_run0Rows.map Grid.ofRows
private theorem box26365_10_gram45_run0_eq : (box26365_10_gram44_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram45_run0 := by decide +kernel

private theorem box26365_10_gram45_run : box26365_10_gram44_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram45_run0 :=
  box26365_10_gram45_run0_eq

def box26365_10_gram45 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram45_checked : box26365_10_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram45_run (by decide +kernel)

private theorem box26365_10_gram46_run : box26365_10_gram44_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram44_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram44_right

private def box26365_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram44_right 0 0 2 9 (-139059443395828) false).map Grid.toRows)
private def box26365_10_gram46_left : Option (Grid 12) := box26365_10_gram46_leftRows.map Grid.ofRows
private theorem box26365_10_gram46_left_eq : splitChild? row26365Orientation.signs box26365_10_gram44_right 0 0 2 9 (-139059443395828) false = box26365_10_gram46_left := by decide +kernel

private def box26365_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram44_right 0 0 2 9 (-139059443395828) true).map Grid.toRows)
private def box26365_10_gram46_right : Option (Grid 12) := box26365_10_gram46_rightRows.map Grid.ofRows
private theorem box26365_10_gram46_right_eq : splitChild? row26365Orientation.signs box26365_10_gram44_right 0 0 2 9 (-139059443395828) true = box26365_10_gram46_right := by decide +kernel

private def box26365_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram46_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_10_gram47_run0 : Option (Grid 12) := box26365_10_gram47_run0Rows.map Grid.ofRows
private theorem box26365_10_gram47_run0_eq : (box26365_10_gram46_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_10_gram47_run0 := by decide +kernel

private theorem box26365_10_gram47_run : box26365_10_gram46_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_10_gram47_run0 :=
  box26365_10_gram47_run0_eq

private def box26365_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram47_run0 0 0 2 4 (-124631458293210) false).map Grid.toRows)
private def box26365_10_gram47_left : Option (Grid 12) := box26365_10_gram47_leftRows.map Grid.ofRows
private theorem box26365_10_gram47_left_eq : splitChild? row26365Orientation.signs box26365_10_gram47_run0 0 0 2 4 (-124631458293210) false = box26365_10_gram47_left := by decide +kernel

private def box26365_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram47_run0 0 0 2 4 (-124631458293210) true).map Grid.toRows)
private def box26365_10_gram47_right : Option (Grid 12) := box26365_10_gram47_rightRows.map Grid.ofRows
private theorem box26365_10_gram47_right_eq : splitChild? row26365Orientation.signs box26365_10_gram47_run0 0 0 2 4 (-124631458293210) true = box26365_10_gram47_right := by decide +kernel

private def box26365_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram47_left.bind (run row26365Orientation.signs 27 0xa953a3215321a386a1865293a8215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140))).map Grid.toRows)
private def box26365_10_gram48_run0 : Option (Grid 12) := box26365_10_gram48_run0Rows.map Grid.ofRows
private theorem box26365_10_gram48_run0_eq : (box26365_10_gram47_left.bind (run row26365Orientation.signs 27 0xa953a3215321a386a1865293a8215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140)) = box26365_10_gram48_run0 := by decide +kernel

private theorem box26365_10_gram48_run : box26365_10_gram47_left.bind (run row26365Orientation.signs 27 0xa953a3215321a386a1865293a8215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140) = box26365_10_gram48_run0 :=
  box26365_10_gram48_run0_eq

private def box26365_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram48_run0 0 0 2 9 (-150524815848986) false).map Grid.toRows)
private def box26365_10_gram48_left : Option (Grid 12) := box26365_10_gram48_leftRows.map Grid.ofRows
private theorem box26365_10_gram48_left_eq : splitChild? row26365Orientation.signs box26365_10_gram48_run0 0 0 2 9 (-150524815848986) false = box26365_10_gram48_left := by decide +kernel

private def box26365_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram48_run0 0 0 2 9 (-150524815848986) true).map Grid.toRows)
private def box26365_10_gram48_right : Option (Grid 12) := box26365_10_gram48_rightRows.map Grid.ofRows
private theorem box26365_10_gram48_right_eq : splitChild? row26365Orientation.signs box26365_10_gram48_run0 0 0 2 9 (-150524815848986) true = box26365_10_gram48_right := by decide +kernel

private def box26365_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram48_left.bind (run row26365Orientation.signs 6 0x5293a2515321914052939072))).map Grid.toRows)
private def box26365_10_gram49_run0 : Option (Grid 12) := box26365_10_gram49_run0Rows.map Grid.ofRows
private theorem box26365_10_gram49_run0_eq : (box26365_10_gram48_left.bind (run row26365Orientation.signs 6 0x5293a2515321914052939072)) = box26365_10_gram49_run0 := by decide +kernel

private theorem box26365_10_gram49_run : box26365_10_gram48_left.bind (run row26365Orientation.signs 6 0x5293a2515321914052939072) = box26365_10_gram49_run0 :=
  box26365_10_gram49_run0_eq

private def box26365_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram49_run0 0 0 2 4 (-132857114069281) false).map Grid.toRows)
private def box26365_10_gram49_left : Option (Grid 12) := box26365_10_gram49_leftRows.map Grid.ofRows
private theorem box26365_10_gram49_left_eq : splitChild? row26365Orientation.signs box26365_10_gram49_run0 0 0 2 4 (-132857114069281) false = box26365_10_gram49_left := by decide +kernel

private def box26365_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram49_run0 0 0 2 4 (-132857114069281) true).map Grid.toRows)
private def box26365_10_gram49_right : Option (Grid 12) := box26365_10_gram49_rightRows.map Grid.ofRows
private theorem box26365_10_gram49_right_eq : splitChild? row26365Orientation.signs box26365_10_gram49_run0 0 0 2 4 (-132857114069281) true = box26365_10_gram49_right := by decide +kernel

private def box26365_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram49_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_10_gram50_run0 : Option (Grid 12) := box26365_10_gram50_run0Rows.map Grid.ofRows
private theorem box26365_10_gram50_run0_eq : (box26365_10_gram49_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_10_gram50_run0 := by decide +kernel

private theorem box26365_10_gram50_run : box26365_10_gram49_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_10_gram50_run0 :=
  box26365_10_gram50_run0_eq

def box26365_10_gram50 : Tree 12 := .close 1 0x4120
private theorem box26365_10_gram50_checked : box26365_10_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram50_run (by decide +kernel)

private def box26365_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram49_right.bind (run row26365Orientation.signs 32 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a195619421945293a962a251934190419140a297a18691a56194a962a742a25190419140a18691a56194a9629041a29791a5a962a742a251a297a18661947492a7429642))).map Grid.toRows)
private def box26365_10_gram51_run0 : Option (Grid 12) := box26365_10_gram51_run0Rows.map Grid.ofRows
private theorem box26365_10_gram51_run0_eq : (box26365_10_gram49_right.bind (run row26365Orientation.signs 32 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a195619421945293a962a251934190419140a297a18691a56194a962a742a25190419140a18691a56194a9629041a29791a5a962a742a251a297a18661947492a7429642)) = box26365_10_gram51_run0 := by decide +kernel

private def box26365_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram51_run0.bind (run row26365Orientation.signs 14 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194))).map Grid.toRows)
private def box26365_10_gram51_run32 : Option (Grid 12) := box26365_10_gram51_run32Rows.map Grid.ofRows
private theorem box26365_10_gram51_run32_eq : (box26365_10_gram51_run0.bind (run row26365Orientation.signs 14 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194)) = box26365_10_gram51_run32 := by decide +kernel

private theorem box26365_10_gram51_run : box26365_10_gram49_right.bind (run row26365Orientation.signs 46 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a195619421945293a962a251934190419140a297a18691a56194a962a742a25190419140a18691a56194a9629041a29791a5a962a742a251a297a18661947492a7429642) = box26365_10_gram51_run32 :=
  run_from_eq row26365Orientation.signs 32 14 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a195619421945293a962a251934190419140a297a18691a56194a962a742a25190419140a18691a56194a9629041a29791a5a962a742a251a297a18661947492a7429642 box26365_10_gram51_run0_eq (box26365_10_gram51_run32_eq)

def box26365_10_gram51 : Tree 12 := .close 46 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a195619421945293a962a251934190419140a297a18691a56194a962a742a25190419140a18691a56194a9629041a29791a5a962a742a251a297a18661947492a7429642
private theorem box26365_10_gram51_checked : box26365_10_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram51_run (by decide +kernel)

def box26365_10_gram49 : Tree 12 := .split 6 0x5293a2515321914052939072 2 4 (-132857114069281) box26365_10_gram50 box26365_10_gram51
private theorem box26365_10_gram49_checked : box26365_10_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram49_run box26365_10_gram49_left_eq box26365_10_gram49_right_eq box26365_10_gram50_checked box26365_10_gram51_checked

private def box26365_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram48_right.bind (run row26365Orientation.signs 32 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041a8215321964093409140a297a38691a5a195639421945293a962a95193419041a29791a5a195a953a962a251a3219140a297a386639452937492639290729642))).map Grid.toRows)
private def box26365_10_gram52_run0 : Option (Grid 12) := box26365_10_gram52_run0Rows.map Grid.ofRows
private theorem box26365_10_gram52_run0_eq : (box26365_10_gram48_right.bind (run row26365Orientation.signs 32 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041a8215321964093409140a297a38691a5a195639421945293a962a95193419041a29791a5a195a953a962a251a3219140a297a386639452937492639290729642)) = box26365_10_gram52_run0 := by decide +kernel

private def box26365_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram52_run0.bind (run row26365Orientation.signs 20 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041))).map Grid.toRows)
private def box26365_10_gram52_run32 : Option (Grid 12) := box26365_10_gram52_run32Rows.map Grid.ofRows
private theorem box26365_10_gram52_run32_eq : (box26365_10_gram52_run0.bind (run row26365Orientation.signs 20 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041)) = box26365_10_gram52_run32 := by decide +kernel

private theorem box26365_10_gram52_run : box26365_10_gram48_right.bind (run row26365Orientation.signs 52 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041a8215321964093409140a297a38691a5a195639421945293a962a95193419041a29791a5a195a953a962a251a3219140a297a386639452937492639290729642) = box26365_10_gram52_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041a8215321964093409140a297a38691a5a195639421945293a962a95193419041a29791a5a195a953a962a251a3219140a297a386639452937492639290729642 box26365_10_gram52_run0_eq (box26365_10_gram52_run32_eq)

def box26365_10_gram52 : Tree 12 := .close 52 0x986198319340914098ba61a9b9a781a691a5a195a7946194a953a962a742a861a251a34193419041a8215321964093409140a297a38691a5a195639421945293a962a95193419041a29791a5a195a953a962a251a3219140a297a386639452937492639290729642
private theorem box26365_10_gram52_checked : box26365_10_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram52_run (by decide +kernel)

def box26365_10_gram48 : Tree 12 := .split 27 0xa953a3215321a386a1865293a8215321a297a1655293704265a1a951a25153216340a186639452937492964260429132a82132402140 2 9 (-150524815848986) box26365_10_gram49 box26365_10_gram52
private theorem box26365_10_gram48_checked : box26365_10_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram48_run box26365_10_gram48_left_eq box26365_10_gram48_right_eq box26365_10_gram49_checked box26365_10_gram52_checked

private theorem box26365_10_gram53_run : box26365_10_gram47_right.bind (run row26365Orientation.signs 0 0x0) = box26365_10_gram47_right :=
  run_from_zero row26365Orientation.signs 0 box26365_10_gram47_right

private def box26365_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram47_right 0 0 2 9 (-150524815848986) false).map Grid.toRows)
private def box26365_10_gram53_left : Option (Grid 12) := box26365_10_gram53_leftRows.map Grid.ofRows
private theorem box26365_10_gram53_left_eq : splitChild? row26365Orientation.signs box26365_10_gram47_right 0 0 2 9 (-150524815848986) false = box26365_10_gram53_left := by decide +kernel

private def box26365_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram47_right 0 0 2 9 (-150524815848986) true).map Grid.toRows)
private def box26365_10_gram53_right : Option (Grid 12) := box26365_10_gram53_rightRows.map Grid.ofRows
private theorem box26365_10_gram53_right_eq : splitChild? row26365Orientation.signs box26365_10_gram47_right 0 0 2 9 (-150524815848986) true = box26365_10_gram53_right := by decide +kernel

private def box26365_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram53_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_10_gram54_run0 : Option (Grid 12) := box26365_10_gram54_run0Rows.map Grid.ofRows
private theorem box26365_10_gram54_run0_eq : (box26365_10_gram53_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_10_gram54_run0 := by decide +kernel

private theorem box26365_10_gram54_run : box26365_10_gram53_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_10_gram54_run0 :=
  box26365_10_gram54_run0_eq

private def box26365_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram54_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram54_left : Option (Grid 12) := box26365_10_gram54_leftRows.map Grid.ofRows
private theorem box26365_10_gram54_left_eq : splitChild? row26365Orientation.signs box26365_10_gram54_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram54_left := by decide +kernel

private def box26365_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram54_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram54_right : Option (Grid 12) := box26365_10_gram54_rightRows.map Grid.ofRows
private theorem box26365_10_gram54_right_eq : splitChild? row26365Orientation.signs box26365_10_gram54_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram54_right := by decide +kernel

private def box26365_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram54_left.bind (run row26365Orientation.signs 5 0x9130a297704232402140))).map Grid.toRows)
private def box26365_10_gram55_run0 : Option (Grid 12) := box26365_10_gram55_run0Rows.map Grid.ofRows
private theorem box26365_10_gram55_run0_eq : (box26365_10_gram54_left.bind (run row26365Orientation.signs 5 0x9130a297704232402140)) = box26365_10_gram55_run0 := by decide +kernel

private theorem box26365_10_gram55_run : box26365_10_gram54_left.bind (run row26365Orientation.signs 5 0x9130a297704232402140) = box26365_10_gram55_run0 :=
  box26365_10_gram55_run0_eq

private def box26365_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram55_run0 0 0 2 9 (-156257502075565) false).map Grid.toRows)
private def box26365_10_gram55_left : Option (Grid 12) := box26365_10_gram55_leftRows.map Grid.ofRows
private theorem box26365_10_gram55_left_eq : splitChild? row26365Orientation.signs box26365_10_gram55_run0 0 0 2 9 (-156257502075565) false = box26365_10_gram55_left := by decide +kernel

private def box26365_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram55_run0 0 0 2 9 (-156257502075565) true).map Grid.toRows)
private def box26365_10_gram55_right : Option (Grid 12) := box26365_10_gram55_rightRows.map Grid.ofRows
private theorem box26365_10_gram55_right_eq : splitChild? row26365Orientation.signs box26365_10_gram55_run0 0 0 2 9 (-156257502075565) true = box26365_10_gram55_right := by decide +kernel

private def box26365_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram55_left.bind (run row26365Orientation.signs 8 0xa821a165529365a19140a1869072a821))).map Grid.toRows)
private def box26365_10_gram56_run0 : Option (Grid 12) := box26365_10_gram56_run0Rows.map Grid.ofRows
private theorem box26365_10_gram56_run0_eq : (box26365_10_gram55_left.bind (run row26365Orientation.signs 8 0xa821a165529365a19140a1869072a821)) = box26365_10_gram56_run0 := by decide +kernel

private theorem box26365_10_gram56_run : box26365_10_gram55_left.bind (run row26365Orientation.signs 8 0xa821a165529365a19140a1869072a821) = box26365_10_gram56_run0 :=
  box26365_10_gram56_run0_eq

private def box26365_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram56_run0 0 0 2 4 (-120518630405175) false).map Grid.toRows)
private def box26365_10_gram56_left : Option (Grid 12) := box26365_10_gram56_leftRows.map Grid.ofRows
private theorem box26365_10_gram56_left_eq : splitChild? row26365Orientation.signs box26365_10_gram56_run0 0 0 2 4 (-120518630405175) false = box26365_10_gram56_left := by decide +kernel

private def box26365_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram56_run0 0 0 2 4 (-120518630405175) true).map Grid.toRows)
private def box26365_10_gram56_right : Option (Grid 12) := box26365_10_gram56_rightRows.map Grid.ofRows
private theorem box26365_10_gram56_right_eq : splitChild? row26365Orientation.signs box26365_10_gram56_run0 0 0 2 4 (-120518630405175) true = box26365_10_gram56_right := by decide +kernel

private def box26365_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram56_left.bind (run row26365Orientation.signs 20 0xa165659365a1532121609340634061406310a186619460945293964290426042a821532132402140))).map Grid.toRows)
private def box26365_10_gram57_run0 : Option (Grid 12) := box26365_10_gram57_run0Rows.map Grid.ofRows
private theorem box26365_10_gram57_run0_eq : (box26365_10_gram56_left.bind (run row26365Orientation.signs 20 0xa165659365a1532121609340634061406310a186619460945293964290426042a821532132402140)) = box26365_10_gram57_run0 := by decide +kernel

private theorem box26365_10_gram57_run : box26365_10_gram56_left.bind (run row26365Orientation.signs 20 0xa165659365a1532121609340634061406310a186619460945293964290426042a821532132402140) = box26365_10_gram57_run0 :=
  box26365_10_gram57_run0_eq

def box26365_10_gram57 : Tree 12 := .close 20 0xa165659365a1532121609340634061406310a186619460945293964290426042a821532132402140
private theorem box26365_10_gram57_checked : box26365_10_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram57_run (by decide +kernel)

private def box26365_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram56_right.bind (run row26365Orientation.signs 15 0xa165659365a1532121609340634061406310a18661946094964290426042))).map Grid.toRows)
private def box26365_10_gram58_run0 : Option (Grid 12) := box26365_10_gram58_run0Rows.map Grid.ofRows
private theorem box26365_10_gram58_run0_eq : (box26365_10_gram56_right.bind (run row26365Orientation.signs 15 0xa165659365a1532121609340634061406310a18661946094964290426042)) = box26365_10_gram58_run0 := by decide +kernel

private theorem box26365_10_gram58_run : box26365_10_gram56_right.bind (run row26365Orientation.signs 15 0xa165659365a1532121609340634061406310a18661946094964290426042) = box26365_10_gram58_run0 :=
  box26365_10_gram58_run0_eq

def box26365_10_gram58 : Tree 12 := .close 15 0xa165659365a1532121609340634061406310a18661946094964290426042
private theorem box26365_10_gram58_checked : box26365_10_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram58_run (by decide +kernel)

def box26365_10_gram56 : Tree 12 := .split 8 0xa821a165529365a19140a1869072a821 2 4 (-120518630405175) box26365_10_gram57 box26365_10_gram58
private theorem box26365_10_gram56_checked : box26365_10_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram56_run box26365_10_gram56_left_eq box26365_10_gram56_right_eq box26365_10_gram57_checked box26365_10_gram58_checked

private def box26365_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram55_right.bind (run row26365Orientation.signs 22 0x92409042904191a5a962a251a297a186619421945293a742a951a82153219140a297a186529390729642a821))).map Grid.toRows)
private def box26365_10_gram59_run0 : Option (Grid 12) := box26365_10_gram59_run0Rows.map Grid.ofRows
private theorem box26365_10_gram59_run0_eq : (box26365_10_gram55_right.bind (run row26365Orientation.signs 22 0x92409042904191a5a962a251a297a186619421945293a742a951a82153219140a297a186529390729642a821)) = box26365_10_gram59_run0 := by decide +kernel

private theorem box26365_10_gram59_run : box26365_10_gram55_right.bind (run row26365Orientation.signs 22 0x92409042904191a5a962a251a297a186619421945293a742a951a82153219140a297a186529390729642a821) = box26365_10_gram59_run0 :=
  box26365_10_gram59_run0_eq

def box26365_10_gram59 : Tree 12 := .close 22 0x92409042904191a5a962a251a297a186619421945293a742a951a82153219140a297a186529390729642a821
private theorem box26365_10_gram59_checked : box26365_10_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram59_run (by decide +kernel)

def box26365_10_gram55 : Tree 12 := .split 5 0x9130a297704232402140 2 9 (-156257502075565) box26365_10_gram56 box26365_10_gram59
private theorem box26365_10_gram55_checked : box26365_10_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram55_run box26365_10_gram55_left_eq box26365_10_gram55_right_eq box26365_10_gram56_checked box26365_10_gram59_checked

private def box26365_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram54_right.bind (run row26365Orientation.signs 26 0xa261a2512140a186a16561942194659352935391a821329021909340634091409130a297a165639460946593a74296429042a261))).map Grid.toRows)
private def box26365_10_gram60_run0 : Option (Grid 12) := box26365_10_gram60_run0Rows.map Grid.ofRows
private theorem box26365_10_gram60_run0_eq : (box26365_10_gram54_right.bind (run row26365Orientation.signs 26 0xa261a2512140a186a16561942194659352935391a821329021909340634091409130a297a165639460946593a74296429042a261)) = box26365_10_gram60_run0 := by decide +kernel

private theorem box26365_10_gram60_run : box26365_10_gram54_right.bind (run row26365Orientation.signs 26 0xa261a2512140a186a16561942194659352935391a821329021909340634091409130a297a165639460946593a74296429042a261) = box26365_10_gram60_run0 :=
  box26365_10_gram60_run0_eq

def box26365_10_gram60 : Tree 12 := .close 26 0xa261a2512140a186a16561942194659352935391a821329021909340634091409130a297a165639460946593a74296429042a261
private theorem box26365_10_gram60_checked : box26365_10_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram60_run (by decide +kernel)

def box26365_10_gram54 : Tree 12 := .split 3 0x907270427492 2 4 (-116405802517139) box26365_10_gram55 box26365_10_gram60
private theorem box26365_10_gram54_checked : box26365_10_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram54_run box26365_10_gram54_left_eq box26365_10_gram54_right_eq box26365_10_gram55_checked box26365_10_gram60_checked

private def box26365_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram53_right.bind (run row26365Orientation.signs 11 0xa297a261a951a18690419140913090727042a8217492))).map Grid.toRows)
private def box26365_10_gram61_run0 : Option (Grid 12) := box26365_10_gram61_run0Rows.map Grid.ofRows
private theorem box26365_10_gram61_run0_eq : (box26365_10_gram53_right.bind (run row26365Orientation.signs 11 0xa297a261a951a18690419140913090727042a8217492)) = box26365_10_gram61_run0 := by decide +kernel

private theorem box26365_10_gram61_run : box26365_10_gram53_right.bind (run row26365Orientation.signs 11 0xa297a261a951a18690419140913090727042a8217492) = box26365_10_gram61_run0 :=
  box26365_10_gram61_run0_eq

private def box26365_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram61_run0 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram61_left : Option (Grid 12) := box26365_10_gram61_leftRows.map Grid.ofRows
private theorem box26365_10_gram61_left_eq : splitChild? row26365Orientation.signs box26365_10_gram61_run0 0 0 2 4 (-116405802517139) false = box26365_10_gram61_left := by decide +kernel

private def box26365_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram61_run0 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram61_right : Option (Grid 12) := box26365_10_gram61_rightRows.map Grid.ofRows
private theorem box26365_10_gram61_right_eq : splitChild? row26365Orientation.signs box26365_10_gram61_run0 0 0 2 4 (-116405802517139) true = box26365_10_gram61_right := by decide +kernel

private def box26365_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram61_left.bind (run row26365Orientation.signs 32 0xa297a951a251a821a165529365a15321a186a165529365a1a8215321a297a1656194529365a1a951a25153219140a186a1656194529390729642704265a1a82132402140))).map Grid.toRows)
private def box26365_10_gram62_run0 : Option (Grid 12) := box26365_10_gram62_run0Rows.map Grid.ofRows
private theorem box26365_10_gram62_run0_eq : (box26365_10_gram61_left.bind (run row26365Orientation.signs 32 0xa297a951a251a821a165529365a15321a186a165529365a1a8215321a297a1656194529365a1a951a25153219140a186a1656194529390729642704265a1a82132402140)) = box26365_10_gram62_run0 := by decide +kernel

private def box26365_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram62_run0.bind (run row26365Orientation.signs 2 0xa297a951))).map Grid.toRows)
private def box26365_10_gram62_run32 : Option (Grid 12) := box26365_10_gram62_run32Rows.map Grid.ofRows
private theorem box26365_10_gram62_run32_eq : (box26365_10_gram62_run0.bind (run row26365Orientation.signs 2 0xa297a951)) = box26365_10_gram62_run32 := by decide +kernel

private theorem box26365_10_gram62_run : box26365_10_gram61_left.bind (run row26365Orientation.signs 34 0xa297a951a251a821a165529365a15321a186a165529365a1a8215321a297a1656194529365a1a951a25153219140a186a1656194529390729642704265a1a82132402140) = box26365_10_gram62_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xa297a951a251a821a165529365a15321a186a165529365a1a8215321a297a1656194529365a1a951a25153219140a186a1656194529390729642704265a1a82132402140 box26365_10_gram62_run0_eq (box26365_10_gram62_run32_eq)

private def box26365_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram62_run32 0 0 2 9 (-144792129622407) false).map Grid.toRows)
private def box26365_10_gram62_left : Option (Grid 12) := box26365_10_gram62_leftRows.map Grid.ofRows
private theorem box26365_10_gram62_left_eq : splitChild? row26365Orientation.signs box26365_10_gram62_run32 0 0 2 9 (-144792129622407) false = box26365_10_gram62_left := by decide +kernel

private def box26365_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram62_run32 0 0 2 9 (-144792129622407) true).map Grid.toRows)
private def box26365_10_gram62_right : Option (Grid 12) := box26365_10_gram62_rightRows.map Grid.ofRows
private theorem box26365_10_gram62_right_eq : splitChild? row26365Orientation.signs box26365_10_gram62_run32 0 0 2 9 (-144792129622407) true = box26365_10_gram62_right := by decide +kernel

private def box26365_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram62_left.bind (run row26365Orientation.signs 19 0x80318021214081a6a19561942194a962a2519140a297a18691a56194219452939072a9629642))).map Grid.toRows)
private def box26365_10_gram63_run0 : Option (Grid 12) := box26365_10_gram63_run0Rows.map Grid.ofRows
private theorem box26365_10_gram63_run0_eq : (box26365_10_gram62_left.bind (run row26365Orientation.signs 19 0x80318021214081a6a19561942194a962a2519140a297a18691a56194219452939072a9629642)) = box26365_10_gram63_run0 := by decide +kernel

private theorem box26365_10_gram63_run : box26365_10_gram62_left.bind (run row26365Orientation.signs 19 0x80318021214081a6a19561942194a962a2519140a297a18691a56194219452939072a9629642) = box26365_10_gram63_run0 :=
  box26365_10_gram63_run0_eq

def box26365_10_gram63 : Tree 12 := .close 19 0x80318021214081a6a19561942194a962a2519140a297a18691a56194219452939072a9629642
private theorem box26365_10_gram63_checked : box26365_10_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram63_run (by decide +kernel)

private def box26365_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram62_right.bind (run row26365Orientation.signs 11 0xa186a1956194a962a251914091a552939072a9629642))).map Grid.toRows)
private def box26365_10_gram64_run0 : Option (Grid 12) := box26365_10_gram64_run0Rows.map Grid.ofRows
private theorem box26365_10_gram64_run0_eq : (box26365_10_gram62_right.bind (run row26365Orientation.signs 11 0xa186a1956194a962a251914091a552939072a9629642)) = box26365_10_gram64_run0 := by decide +kernel

private theorem box26365_10_gram64_run : box26365_10_gram62_right.bind (run row26365Orientation.signs 11 0xa186a1956194a962a251914091a552939072a9629642) = box26365_10_gram64_run0 :=
  box26365_10_gram64_run0_eq

def box26365_10_gram64 : Tree 12 := .close 11 0xa186a1956194a962a251914091a552939072a9629642
private theorem box26365_10_gram64_checked : box26365_10_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram64_run (by decide +kernel)

def box26365_10_gram62 : Tree 12 := .split 34 0xa297a951a251a821a165529365a15321a186a165529365a1a8215321a297a1656194529365a1a951a25153219140a186a1656194529390729642704265a1a82132402140 2 9 (-144792129622407) box26365_10_gram63 box26365_10_gram64
private theorem box26365_10_gram62_checked : box26365_10_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram62_run box26365_10_gram62_left_eq box26365_10_gram62_right_eq box26365_10_gram63_checked box26365_10_gram64_checked

private def box26365_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram61_right.bind (run row26365Orientation.signs 6 0x942090429240907270427492))).map Grid.toRows)
private def box26365_10_gram65_run0 : Option (Grid 12) := box26365_10_gram65_run0Rows.map Grid.ofRows
private theorem box26365_10_gram65_run0_eq : (box26365_10_gram61_right.bind (run row26365Orientation.signs 6 0x942090429240907270427492)) = box26365_10_gram65_run0 := by decide +kernel

private theorem box26365_10_gram65_run : box26365_10_gram61_right.bind (run row26365Orientation.signs 6 0x942090429240907270427492) = box26365_10_gram65_run0 :=
  box26365_10_gram65_run0_eq

def box26365_10_gram65 : Tree 12 := .close 6 0x942090429240907270427492
private theorem box26365_10_gram65_checked : box26365_10_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram65_run (by decide +kernel)

def box26365_10_gram61 : Tree 12 := .split 11 0xa297a261a951a18690419140913090727042a8217492 2 4 (-116405802517139) box26365_10_gram62 box26365_10_gram65
private theorem box26365_10_gram61_checked : box26365_10_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram61_run box26365_10_gram61_left_eq box26365_10_gram61_right_eq box26365_10_gram62_checked box26365_10_gram65_checked

def box26365_10_gram53 : Tree 12 := .split 0 0x0 2 9 (-150524815848986) box26365_10_gram54 box26365_10_gram61
private theorem box26365_10_gram53_checked : box26365_10_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram53_run box26365_10_gram53_left_eq box26365_10_gram53_right_eq box26365_10_gram54_checked box26365_10_gram61_checked

def box26365_10_gram47 : Tree 12 := .split 1 0xa297 2 4 (-124631458293210) box26365_10_gram48 box26365_10_gram53
private theorem box26365_10_gram47_checked : box26365_10_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram47_run box26365_10_gram47_left_eq box26365_10_gram47_right_eq box26365_10_gram48_checked box26365_10_gram53_checked

private def box26365_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram46_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_10_gram66_run0 : Option (Grid 12) := box26365_10_gram66_run0Rows.map Grid.ofRows
private theorem box26365_10_gram66_run0_eq : (box26365_10_gram46_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_10_gram66_run0 := by decide +kernel

private theorem box26365_10_gram66_run : box26365_10_gram46_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_10_gram66_run0 :=
  box26365_10_gram66_run0_eq

private def box26365_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram66_run0 0 0 2 4 (-124631458293210) false).map Grid.toRows)
private def box26365_10_gram66_left : Option (Grid 12) := box26365_10_gram66_leftRows.map Grid.ofRows
private theorem box26365_10_gram66_left_eq : splitChild? row26365Orientation.signs box26365_10_gram66_run0 0 0 2 4 (-124631458293210) false = box26365_10_gram66_left := by decide +kernel

private def box26365_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram66_run0 0 0 2 4 (-124631458293210) true).map Grid.toRows)
private def box26365_10_gram66_right : Option (Grid 12) := box26365_10_gram66_rightRows.map Grid.ofRows
private theorem box26365_10_gram66_right_eq : splitChild? row26365Orientation.signs box26365_10_gram66_run0 0 0 2 4 (-124631458293210) true = box26365_10_gram66_right := by decide +kernel

private def box26365_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram66_left.bind (run row26365Orientation.signs 32 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a821a321a297a165a95365a1a951a251a321a386a186a16565a1a82163409140a1656094709265a1a2519041a186639452939642904270429132a82132402140))).map Grid.toRows)
private def box26365_10_gram67_run0 : Option (Grid 12) := box26365_10_gram67_run0Rows.map Grid.ofRows
private theorem box26365_10_gram67_run0_eq : (box26365_10_gram66_left.bind (run row26365Orientation.signs 32 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a821a321a297a165a95365a1a951a251a321a386a186a16565a1a82163409140a1656094709265a1a2519041a186639452939642904270429132a82132402140)) = box26365_10_gram67_run0 := by decide +kernel

private def box26365_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram67_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1))).map Grid.toRows)
private def box26365_10_gram67_run32 : Option (Grid 12) := box26365_10_gram67_run32Rows.map Grid.ofRows
private theorem box26365_10_gram67_run32_eq : (box26365_10_gram67_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1)) = box26365_10_gram67_run32 := by decide +kernel

private def box26365_10_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram67_run32.bind (run row26365Orientation.signs 25 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297))).map Grid.toRows)
private def box26365_10_gram67_run64 : Option (Grid 12) := box26365_10_gram67_run64Rows.map Grid.ofRows
private theorem box26365_10_gram67_run64_eq : (box26365_10_gram67_run32.bind (run row26365Orientation.signs 25 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297)) = box26365_10_gram67_run64 := by decide +kernel

private theorem box26365_10_gram67_run : box26365_10_gram66_left.bind (run row26365Orientation.signs 89 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a821a321a297a165a95365a1a951a251a321a386a186a16565a1a82163409140a1656094709265a1a2519041a186639452939642904270429132a82132402140) = box26365_10_gram67_run64 :=
  run_from_eq row26365Orientation.signs 32 57 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a821a321a297a165a95365a1a951a251a321a386a186a16565a1a82163409140a1656094709265a1a2519041a186639452939642904270429132a82132402140 box26365_10_gram67_run0_eq (run_from_eq row26365Orientation.signs 32 25 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1 box26365_10_gram67_run32_eq (box26365_10_gram67_run64_eq))

private def box26365_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram67_run64 0 0 2 9 (-127594070942670) false).map Grid.toRows)
private def box26365_10_gram67_left : Option (Grid 12) := box26365_10_gram67_leftRows.map Grid.ofRows
private theorem box26365_10_gram67_left_eq : splitChild? row26365Orientation.signs box26365_10_gram67_run64 0 0 2 9 (-127594070942670) false = box26365_10_gram67_left := by decide +kernel

private def box26365_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram67_run64 0 0 2 9 (-127594070942670) true).map Grid.toRows)
private def box26365_10_gram67_right : Option (Grid 12) := box26365_10_gram67_rightRows.map Grid.ofRows
private theorem box26365_10_gram67_right_eq : splitChild? row26365Orientation.signs box26365_10_gram67_run64 0 0 2 9 (-127594070942670) true = box26365_10_gram67_right := by decide +kernel

private def box26365_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram67_left.bind (run row26365Orientation.signs 25 0xa041a031a321a386a186a19563946392a962a061a2519341a8219140a297a18691a55293a9539072a9629642a251a821a321))).map Grid.toRows)
private def box26365_10_gram68_run0 : Option (Grid 12) := box26365_10_gram68_run0Rows.map Grid.ofRows
private theorem box26365_10_gram68_run0_eq : (box26365_10_gram67_left.bind (run row26365Orientation.signs 25 0xa041a031a321a386a186a19563946392a962a061a2519341a8219140a297a18691a55293a9539072a9629642a251a821a321)) = box26365_10_gram68_run0 := by decide +kernel

private theorem box26365_10_gram68_run : box26365_10_gram67_left.bind (run row26365Orientation.signs 25 0xa041a031a321a386a186a19563946392a962a061a2519341a8219140a297a18691a55293a9539072a9629642a251a821a321) = box26365_10_gram68_run0 :=
  box26365_10_gram68_run0_eq

def box26365_10_gram68 : Tree 12 := .close 25 0xa041a031a321a386a186a19563946392a962a061a2519341a8219140a297a18691a55293a9539072a9629642a251a821a321
private theorem box26365_10_gram68_checked : box26365_10_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram68_run (by decide +kernel)

private def box26365_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram67_right.bind (run row26365Orientation.signs 9 0x903193219340914091a5a96296429042a251))).map Grid.toRows)
private def box26365_10_gram69_run0 : Option (Grid 12) := box26365_10_gram69_run0Rows.map Grid.ofRows
private theorem box26365_10_gram69_run0_eq : (box26365_10_gram67_right.bind (run row26365Orientation.signs 9 0x903193219340914091a5a96296429042a251)) = box26365_10_gram69_run0 := by decide +kernel

private theorem box26365_10_gram69_run : box26365_10_gram67_right.bind (run row26365Orientation.signs 9 0x903193219340914091a5a96296429042a251) = box26365_10_gram69_run0 :=
  box26365_10_gram69_run0_eq

def box26365_10_gram69 : Tree 12 := .close 9 0x903193219340914091a5a96296429042a251
private theorem box26365_10_gram69_checked : box26365_10_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram69_run (by decide +kernel)

def box26365_10_gram67 : Tree 12 := .split 89 0xa297a386a186a953a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a821a321a297a165a95365a1a951a251a321a386a186a16565a1a82163409140a1656094709265a1a2519041a186639452939642904270429132a82132402140 2 9 (-127594070942670) box26365_10_gram68 box26365_10_gram69
private theorem box26365_10_gram67_checked : box26365_10_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram67_run box26365_10_gram67_left_eq box26365_10_gram67_right_eq box26365_10_gram68_checked box26365_10_gram69_checked

private def box26365_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram66_right.bind (run row26365Orientation.signs 2 0xa2649042))).map Grid.toRows)
private def box26365_10_gram70_run0 : Option (Grid 12) := box26365_10_gram70_run0Rows.map Grid.ofRows
private theorem box26365_10_gram70_run0_eq : (box26365_10_gram66_right.bind (run row26365Orientation.signs 2 0xa2649042)) = box26365_10_gram70_run0 := by decide +kernel

private theorem box26365_10_gram70_run : box26365_10_gram66_right.bind (run row26365Orientation.signs 2 0xa2649042) = box26365_10_gram70_run0 :=
  box26365_10_gram70_run0_eq

private def box26365_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram70_run0 0 0 2 9 (-127594070942670) false).map Grid.toRows)
private def box26365_10_gram70_left : Option (Grid 12) := box26365_10_gram70_leftRows.map Grid.ofRows
private theorem box26365_10_gram70_left_eq : splitChild? row26365Orientation.signs box26365_10_gram70_run0 0 0 2 9 (-127594070942670) false = box26365_10_gram70_left := by decide +kernel

private def box26365_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram70_run0 0 0 2 9 (-127594070942670) true).map Grid.toRows)
private def box26365_10_gram70_right : Option (Grid 12) := box26365_10_gram70_rightRows.map Grid.ofRows
private theorem box26365_10_gram70_right_eq : splitChild? row26365Orientation.signs box26365_10_gram70_run0 0 0 2 9 (-127594070942670) true = box26365_10_gram70_right := by decide +kernel

private def box26365_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram70_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951a821a297a1862194a951a8219140a297a18621949072a9519041a82191409130a186a165659370929072a8216340a2977096a1656394659376926092a9629642))).map Grid.toRows)
private def box26365_10_gram71_run0 : Option (Grid 12) := box26365_10_gram71_run0Rows.map Grid.ofRows
private theorem box26365_10_gram71_run0_eq : (box26365_10_gram70_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951a821a297a1862194a951a8219140a297a18621949072a9519041a82191409130a186a165659370929072a8216340a2977096a1656394659376926092a9629642)) = box26365_10_gram71_run0 := by decide +kernel

private def box26365_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram71_run0.bind (run row26365Orientation.signs 25 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951))).map Grid.toRows)
private def box26365_10_gram71_run32 : Option (Grid 12) := box26365_10_gram71_run32Rows.map Grid.ofRows
private theorem box26365_10_gram71_run32_eq : (box26365_10_gram71_run0.bind (run row26365Orientation.signs 25 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951)) = box26365_10_gram71_run32 := by decide +kernel

private theorem box26365_10_gram71_run : box26365_10_gram70_left.bind (run row26365Orientation.signs 57 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951a821a297a1862194a951a8219140a297a18621949072a9519041a82191409130a186a165659370929072a8216340a2977096a1656394659376926092a9629642) = box26365_10_gram71_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951a821a297a1862194a951a8219140a297a18621949072a9519041a82191409130a186a165659370929072a8216340a2977096a1656394659376926092a9629642 box26365_10_gram71_run0_eq (box26365_10_gram71_run32_eq)

private def box26365_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram71_run32 0 0 2 4 (-116405802517139) false).map Grid.toRows)
private def box26365_10_gram71_left : Option (Grid 12) := box26365_10_gram71_leftRows.map Grid.ofRows
private theorem box26365_10_gram71_left_eq : splitChild? row26365Orientation.signs box26365_10_gram71_run32 0 0 2 4 (-116405802517139) false = box26365_10_gram71_left := by decide +kernel

private def box26365_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_10_gram71_run32 0 0 2 4 (-116405802517139) true).map Grid.toRows)
private def box26365_10_gram71_right : Option (Grid 12) := box26365_10_gram71_rightRows.map Grid.ofRows
private theorem box26365_10_gram71_right_eq : splitChild? row26365Orientation.signs box26365_10_gram71_run32 0 0 2 4 (-116405802517139) true = box26365_10_gram71_right := by decide +kernel

private def box26365_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram71_left.bind (run row26365Orientation.signs 32 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a16563946194219452936392964265a1a951a82132402140))).map Grid.toRows)
private def box26365_10_gram72_run0 : Option (Grid 12) := box26365_10_gram72_run0Rows.map Grid.ofRows
private theorem box26365_10_gram72_run0_eq : (box26365_10_gram71_left.bind (run row26365Orientation.signs 32 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a16563946194219452936392964265a1a951a82132402140)) = box26365_10_gram72_run0 := by decide +kernel

private def box26365_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram72_run0.bind (run row26365Orientation.signs 24 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297))).map Grid.toRows)
private def box26365_10_gram72_run32 : Option (Grid 12) := box26365_10_gram72_run32Rows.map Grid.ofRows
private theorem box26365_10_gram72_run32_eq : (box26365_10_gram72_run0.bind (run row26365Orientation.signs 24 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297)) = box26365_10_gram72_run32 := by decide +kernel

private theorem box26365_10_gram72_run : box26365_10_gram71_left.bind (run row26365Orientation.signs 56 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a16563946194219452936392964265a1a951a82132402140) = box26365_10_gram72_run32 :=
  run_from_eq row26365Orientation.signs 32 24 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a16563946194219452936392964265a1a951a82132402140 box26365_10_gram72_run0_eq (box26365_10_gram72_run32_eq)

def box26365_10_gram72 : Tree 12 := .close 56 0x823132402140321082a681a6a296a195a29461942194a962a951a251a821a297a18691a5a195a962a951a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a16563946194219452936392964265a1a951a82132402140
private theorem box26365_10_gram72_checked : box26365_10_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box26365_10_gram72_run (by decide +kernel)

private def box26365_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram71_right.bind (run row26365Orientation.signs 1 0x9240))).map Grid.toRows)
private def box26365_10_gram73_run0 : Option (Grid 12) := box26365_10_gram73_run0Rows.map Grid.ofRows
private theorem box26365_10_gram73_run0_eq : (box26365_10_gram71_right.bind (run row26365Orientation.signs 1 0x9240)) = box26365_10_gram73_run0 := by decide +kernel

private theorem box26365_10_gram73_run : box26365_10_gram71_right.bind (run row26365Orientation.signs 1 0x9240) = box26365_10_gram73_run0 :=
  box26365_10_gram73_run0_eq

def box26365_10_gram73 : Tree 12 := .close 1 0x9240
private theorem box26365_10_gram73_checked : box26365_10_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram73_run (by decide +kernel)

def box26365_10_gram71 : Tree 12 := .split 57 0xa297a186a16565a1a261a951a821a297a186a16565a1a951a821a297a186a261a951a821a297a186a951a821a297a186a951a821a297a1862194a951a8219140a297a18621949072a9519041a82191409130a186a165659370929072a8216340a2977096a1656394659376926092a9629642 2 4 (-116405802517139) box26365_10_gram72 box26365_10_gram73
private theorem box26365_10_gram71_checked : box26365_10_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram71_run box26365_10_gram71_left_eq box26365_10_gram71_right_eq box26365_10_gram72_checked box26365_10_gram73_checked

private def box26365_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram70_right.bind (run row26365Orientation.signs 32 0xa953a962a352a2515321a297a386a1865293a953a962a84284328132a3215321324061402140a386a376a16521947364659332909340634091406092907290429041a82170966394219452937692609296429132))).map Grid.toRows)
private def box26365_10_gram74_run0 : Option (Grid 12) := box26365_10_gram74_run0Rows.map Grid.ofRows
private theorem box26365_10_gram74_run0_eq : (box26365_10_gram70_right.bind (run row26365Orientation.signs 32 0xa953a962a352a2515321a297a386a1865293a953a962a84284328132a3215321324061402140a386a376a16521947364659332909340634091406092907290429041a82170966394219452937692609296429132)) = box26365_10_gram74_run0 := by decide +kernel

private def box26365_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_10_gram74_run0.bind (run row26365Orientation.signs 10 0xa953a962a352a2515321a297a386a1865293a953))).map Grid.toRows)
private def box26365_10_gram74_run32 : Option (Grid 12) := box26365_10_gram74_run32Rows.map Grid.ofRows
private theorem box26365_10_gram74_run32_eq : (box26365_10_gram74_run0.bind (run row26365Orientation.signs 10 0xa953a962a352a2515321a297a386a1865293a953)) = box26365_10_gram74_run32 := by decide +kernel

private theorem box26365_10_gram74_run : box26365_10_gram70_right.bind (run row26365Orientation.signs 42 0xa953a962a352a2515321a297a386a1865293a953a962a84284328132a3215321324061402140a386a376a16521947364659332909340634091406092907290429041a82170966394219452937692609296429132) = box26365_10_gram74_run32 :=
  run_from_eq row26365Orientation.signs 32 10 0xa953a962a352a2515321a297a386a1865293a953a962a84284328132a3215321324061402140a386a376a16521947364659332909340634091406092907290429041a82170966394219452937692609296429132 box26365_10_gram74_run0_eq (box26365_10_gram74_run32_eq)

def box26365_10_gram74 : Tree 12 := .close 42 0xa953a962a352a2515321a297a386a1865293a953a962a84284328132a3215321324061402140a386a376a16521947364659332909340634091406092907290429041a82170966394219452937692609296429132
private theorem box26365_10_gram74_checked : box26365_10_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box26365_10_gram74_run (by decide +kernel)

def box26365_10_gram70 : Tree 12 := .split 2 0xa2649042 2 9 (-127594070942670) box26365_10_gram71 box26365_10_gram74
private theorem box26365_10_gram70_checked : box26365_10_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram70_run box26365_10_gram70_left_eq box26365_10_gram70_right_eq box26365_10_gram71_checked box26365_10_gram74_checked

def box26365_10_gram66 : Tree 12 := .split 1 0x7492 2 4 (-124631458293210) box26365_10_gram67 box26365_10_gram70
private theorem box26365_10_gram66_checked : box26365_10_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram66_run box26365_10_gram66_left_eq box26365_10_gram66_right_eq box26365_10_gram67_checked box26365_10_gram70_checked

def box26365_10_gram46 : Tree 12 := .split 0 0x0 2 9 (-139059443395828) box26365_10_gram47 box26365_10_gram66
private theorem box26365_10_gram46_checked : box26365_10_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram46_run box26365_10_gram46_left_eq box26365_10_gram46_right_eq box26365_10_gram47_checked box26365_10_gram66_checked

def box26365_10_gram44 : Tree 12 := .split 0 0x0 2 4 (-141082769845351) box26365_10_gram45 box26365_10_gram46
theorem box26365_10_gram44_checked : box26365_10_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram44_run box26365_10_gram44_left_eq box26365_10_gram44_right_eq box26365_10_gram45_checked box26365_10_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
