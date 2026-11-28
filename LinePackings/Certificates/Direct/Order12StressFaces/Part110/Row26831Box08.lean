module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26831_8_start : Option (Grid 12) := box26831_8_startRows.map Grid.ofRows
private theorem box26831_8_start_eq : (some (angleStart row26831Pattern row26831Cuts (206743370393976, 207112806300908))) = box26831_8_start := by decide +kernel

private def box26831_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_start.bind (run row26831Orientation.signs 16 0x2130321021308510321050412130321054a1a081a184b493b183b08380438041))).map Grid.toRows)
private def box26831_8_gram0_run0 : Option (Grid 12) := box26831_8_gram0_run0Rows.map Grid.ofRows
private theorem box26831_8_gram0_run0_eq : (box26831_8_start.bind (run row26831Orientation.signs 16 0x2130321021308510321050412130321054a1a081a184b493b183b08380438041)) = box26831_8_gram0_run0 := by decide +kernel

private theorem box26831_8_gram0_run : box26831_8_start.bind (run row26831Orientation.signs 16 0x2130321021308510321050412130321054a1a081a184b493b183b08380438041) = box26831_8_gram0_run0 :=
  box26831_8_gram0_run0_eq

private def box26831_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_run0 0 0 1 6 (114671920349500) false).map Grid.toRows)
private def box26831_8_gram0_left : Option (Grid 12) := box26831_8_gram0_leftRows.map Grid.ofRows
private theorem box26831_8_gram0_left_eq : splitChild? row26831Orientation.signs box26831_8_gram0_run0 0 0 1 6 (114671920349500) false = box26831_8_gram0_left := by decide +kernel

private def box26831_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_run0 0 0 1 6 (114671920349500) true).map Grid.toRows)
private def box26831_8_gram0_right : Option (Grid 12) := box26831_8_gram0_rightRows.map Grid.ofRows
private theorem box26831_8_gram0_right_eq : splitChild? row26831Orientation.signs box26831_8_gram0_run0 0 0 1 6 (114671920349500) true = box26831_8_gram0_right := by decide +kernel

private theorem box26831_8_gram1_run : box26831_8_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_8_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_8_gram0_left

private def box26831_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_left 0 0 6 8 (-114671920349500) false).map Grid.toRows)
private def box26831_8_gram1_left : Option (Grid 12) := box26831_8_gram1_leftRows.map Grid.ofRows
private theorem box26831_8_gram1_left_eq : splitChild? row26831Orientation.signs box26831_8_gram0_left 0 0 6 8 (-114671920349500) false = box26831_8_gram1_left := by decide +kernel

private def box26831_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_left 0 0 6 8 (-114671920349500) true).map Grid.toRows)
private def box26831_8_gram1_right : Option (Grid 12) := box26831_8_gram1_rightRows.map Grid.ofRows
private theorem box26831_8_gram1_right_eq : splitChild? row26831Orientation.signs box26831_8_gram0_left 0 0 6 8 (-114671920349500) true = box26831_8_gram1_right := by decide +kernel

private theorem box26831_8_gram2_run : box26831_8_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_8_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_8_gram1_left

private def box26831_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram1_left 0 0 1 6 (68451477373796) false).map Grid.toRows)
private def box26831_8_gram2_left : Option (Grid 12) := box26831_8_gram2_leftRows.map Grid.ofRows
private theorem box26831_8_gram2_left_eq : splitChild? row26831Orientation.signs box26831_8_gram1_left 0 0 1 6 (68451477373796) false = box26831_8_gram2_left := by decide +kernel

private def box26831_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram1_left 0 0 1 6 (68451477373796) true).map Grid.toRows)
private def box26831_8_gram2_right : Option (Grid 12) := box26831_8_gram2_rightRows.map Grid.ofRows
private theorem box26831_8_gram2_right_eq : splitChild? row26831Orientation.signs box26831_8_gram1_left 0 0 1 6 (68451477373796) true = box26831_8_gram2_right := by decide +kernel

private def box26831_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram2_left.bind (run row26831Orientation.signs 10 0x61b8b1622180823082b6b29696b3638060816351))).map Grid.toRows)
private def box26831_8_gram3_run0 : Option (Grid 12) := box26831_8_gram3_run0Rows.map Grid.ofRows
private theorem box26831_8_gram3_run0_eq : (box26831_8_gram2_left.bind (run row26831Orientation.signs 10 0x61b8b1622180823082b6b29696b3638060816351)) = box26831_8_gram3_run0 := by decide +kernel

private theorem box26831_8_gram3_run : box26831_8_gram2_left.bind (run row26831Orientation.signs 10 0x61b8b1622180823082b6b29696b3638060816351) = box26831_8_gram3_run0 :=
  box26831_8_gram3_run0_eq

def box26831_8_gram3 : Tree 12 := .close 10 0x61b8b1622180823082b6b29696b3638060816351
private theorem box26831_8_gram3_checked : box26831_8_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_8_gram3_run (by decide +kernel)

private theorem box26831_8_gram4_run : box26831_8_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_8_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_8_gram2_right

private def box26831_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram2_right 0 0 6 8 (-160892363325204) false).map Grid.toRows)
private def box26831_8_gram4_left : Option (Grid 12) := box26831_8_gram4_leftRows.map Grid.ofRows
private theorem box26831_8_gram4_left_eq : splitChild? row26831Orientation.signs box26831_8_gram2_right 0 0 6 8 (-160892363325204) false = box26831_8_gram4_left := by decide +kernel

private def box26831_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram2_right 0 0 6 8 (-160892363325204) true).map Grid.toRows)
private def box26831_8_gram4_right : Option (Grid 12) := box26831_8_gram4_rightRows.map Grid.ofRows
private theorem box26831_8_gram4_right_eq : splitChild? row26831Orientation.signs box26831_8_gram2_right 0 0 6 8 (-160892363325204) true = box26831_8_gram4_right := by decide +kernel

private def box26831_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram4_left.bind (run row26831Orientation.signs 10 0x21b6b2535261218082b6b253526161b8b165b586))).map Grid.toRows)
private def box26831_8_gram5_run0 : Option (Grid 12) := box26831_8_gram5_run0Rows.map Grid.ofRows
private theorem box26831_8_gram5_run0_eq : (box26831_8_gram4_left.bind (run row26831Orientation.signs 10 0x21b6b2535261218082b6b253526161b8b165b586)) = box26831_8_gram5_run0 := by decide +kernel

private theorem box26831_8_gram5_run : box26831_8_gram4_left.bind (run row26831Orientation.signs 10 0x21b6b2535261218082b6b253526161b8b165b586) = box26831_8_gram5_run0 :=
  box26831_8_gram5_run0_eq

def box26831_8_gram5 : Tree 12 := .close 10 0x21b6b2535261218082b6b253526161b8b165b586
private theorem box26831_8_gram5_checked : box26831_8_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_8_gram5_run (by decide +kernel)

private def box26831_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram4_right.bind (run row26831Orientation.signs 14 0x9184986496b391b3b163648163416431638061808610631064b86081))).map Grid.toRows)
private def box26831_8_gram6_run0 : Option (Grid 12) := box26831_8_gram6_run0Rows.map Grid.ofRows
private theorem box26831_8_gram6_run0_eq : (box26831_8_gram4_right.bind (run row26831Orientation.signs 14 0x9184986496b391b3b163648163416431638061808610631064b86081)) = box26831_8_gram6_run0 := by decide +kernel

private theorem box26831_8_gram6_run : box26831_8_gram4_right.bind (run row26831Orientation.signs 14 0x9184986496b391b3b163648163416431638061808610631064b86081) = box26831_8_gram6_run0 :=
  box26831_8_gram6_run0_eq

def box26831_8_gram6 : Tree 12 := .close 14 0x9184986496b391b3b163648163416431638061808610631064b86081
private theorem box26831_8_gram6_checked : box26831_8_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram6_run (by decide +kernel)

def box26831_8_gram4 : Tree 12 := .split 0 0x0 6 8 (-160892363325204) box26831_8_gram5 box26831_8_gram6
private theorem box26831_8_gram4_checked : box26831_8_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_8_gram4_run box26831_8_gram4_left_eq box26831_8_gram4_right_eq box26831_8_gram5_checked box26831_8_gram6_checked

def box26831_8_gram2 : Tree 12 := .split 0 0x0 1 6 (68451477373796) box26831_8_gram3 box26831_8_gram4
private theorem box26831_8_gram2_checked : box26831_8_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_8_gram2_run box26831_8_gram2_left_eq box26831_8_gram2_right_eq box26831_8_gram3_checked box26831_8_gram4_checked

private def box26831_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_8_gram7_run0 : Option (Grid 12) := box26831_8_gram7_run0Rows.map Grid.ofRows
private theorem box26831_8_gram7_run0_eq : (box26831_8_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_8_gram7_run0 := by decide +kernel

private theorem box26831_8_gram7_run : box26831_8_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_8_gram7_run0 :=
  box26831_8_gram7_run0_eq

def box26831_8_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_8_gram7_checked : box26831_8_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram7_run (by decide +kernel)

def box26831_8_gram1 : Tree 12 := .split 0 0x0 6 8 (-114671920349500) box26831_8_gram2 box26831_8_gram7
private theorem box26831_8_gram1_checked : box26831_8_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_8_gram1_run box26831_8_gram1_left_eq box26831_8_gram1_right_eq box26831_8_gram2_checked box26831_8_gram7_checked

private theorem box26831_8_gram8_run : box26831_8_gram0_right.bind (run row26831Orientation.signs 0 0x0) = box26831_8_gram0_right :=
  run_from_zero row26831Orientation.signs 0 box26831_8_gram0_right

private def box26831_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_right 0 0 6 8 (-114671920349500) false).map Grid.toRows)
private def box26831_8_gram8_left : Option (Grid 12) := box26831_8_gram8_leftRows.map Grid.ofRows
private theorem box26831_8_gram8_left_eq : splitChild? row26831Orientation.signs box26831_8_gram0_right 0 0 6 8 (-114671920349500) false = box26831_8_gram8_left := by decide +kernel

private def box26831_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram0_right 0 0 6 8 (-114671920349500) true).map Grid.toRows)
private def box26831_8_gram8_right : Option (Grid 12) := box26831_8_gram8_rightRows.map Grid.ofRows
private theorem box26831_8_gram8_right_eq : splitChild? row26831Orientation.signs box26831_8_gram0_right 0 0 6 8 (-114671920349500) true = box26831_8_gram8_right := by decide +kernel

private theorem box26831_8_gram9_run : box26831_8_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_8_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_8_gram8_left

private def box26831_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram8_left 0 0 1 6 (160892363325204) false).map Grid.toRows)
private def box26831_8_gram9_left : Option (Grid 12) := box26831_8_gram9_leftRows.map Grid.ofRows
private theorem box26831_8_gram9_left_eq : splitChild? row26831Orientation.signs box26831_8_gram8_left 0 0 1 6 (160892363325204) false = box26831_8_gram9_left := by decide +kernel

private def box26831_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram8_left 0 0 1 6 (160892363325204) true).map Grid.toRows)
private def box26831_8_gram9_right : Option (Grid 12) := box26831_8_gram9_rightRows.map Grid.ofRows
private theorem box26831_8_gram9_right_eq : splitChild? row26831Orientation.signs box26831_8_gram8_left 0 0 1 6 (160892363325204) true = box26831_8_gram9_right := by decide +kernel

private def box26831_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051))).map Grid.toRows)
private def box26831_8_gram10_run0 : Option (Grid 12) := box26831_8_gram10_run0Rows.map Grid.ofRows
private theorem box26831_8_gram10_run0_eq : (box26831_8_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051)) = box26831_8_gram10_run0 := by decide +kernel

private theorem box26831_8_gram10_run : box26831_8_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051) = box26831_8_gram10_run0 :=
  box26831_8_gram10_run0_eq

private def box26831_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram10_run0 0 0 6 8 (-160892363325204) false).map Grid.toRows)
private def box26831_8_gram10_left : Option (Grid 12) := box26831_8_gram10_leftRows.map Grid.ofRows
private theorem box26831_8_gram10_left_eq : splitChild? row26831Orientation.signs box26831_8_gram10_run0 0 0 6 8 (-160892363325204) false = box26831_8_gram10_left := by decide +kernel

private def box26831_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram10_run0 0 0 6 8 (-160892363325204) true).map Grid.toRows)
private def box26831_8_gram10_right : Option (Grid 12) := box26831_8_gram10_rightRows.map Grid.ofRows
private theorem box26831_8_gram10_right_eq : splitChild? row26831Orientation.signs box26831_8_gram10_run0 0 0 6 8 (-160892363325204) true = box26831_8_gram10_right := by decide +kernel

private def box26831_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram10_left.bind (run row26831Orientation.signs 21 0xb062b031b180b165b084b563b453b253b0625261632160213280218082b6b25354a1b586a165a6816381))).map Grid.toRows)
private def box26831_8_gram11_run0 : Option (Grid 12) := box26831_8_gram11_run0Rows.map Grid.ofRows
private theorem box26831_8_gram11_run0_eq : (box26831_8_gram10_left.bind (run row26831Orientation.signs 21 0xb062b031b180b165b084b563b453b253b0625261632160213280218082b6b25354a1b586a165a6816381)) = box26831_8_gram11_run0 := by decide +kernel

private theorem box26831_8_gram11_run : box26831_8_gram10_left.bind (run row26831Orientation.signs 21 0xb062b031b180b165b084b563b453b253b0625261632160213280218082b6b25354a1b586a165a6816381) = box26831_8_gram11_run0 :=
  box26831_8_gram11_run0_eq

def box26831_8_gram11 : Tree 12 := .close 21 0xb062b031b180b165b084b563b453b253b0625261632160213280218082b6b25354a1b586a165a6816381
private theorem box26831_8_gram11_checked : box26831_8_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_8_gram11_run (by decide +kernel)

private def box26831_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram10_right.bind (run row26831Orientation.signs 19 0x52b15261618021808230321082b6b165b563b2536081526163806180216086106310b5866081))).map Grid.toRows)
private def box26831_8_gram12_run0 : Option (Grid 12) := box26831_8_gram12_run0Rows.map Grid.ofRows
private theorem box26831_8_gram12_run0_eq : (box26831_8_gram10_right.bind (run row26831Orientation.signs 19 0x52b15261618021808230321082b6b165b563b2536081526163806180216086106310b5866081)) = box26831_8_gram12_run0 := by decide +kernel

private theorem box26831_8_gram12_run : box26831_8_gram10_right.bind (run row26831Orientation.signs 19 0x52b15261618021808230321082b6b165b563b2536081526163806180216086106310b5866081) = box26831_8_gram12_run0 :=
  box26831_8_gram12_run0_eq

def box26831_8_gram12 : Tree 12 := .close 19 0x52b15261618021808230321082b6b165b563b2536081526163806180216086106310b5866081
private theorem box26831_8_gram12_checked : box26831_8_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram12_run (by decide +kernel)

def box26831_8_gram10 : Tree 12 := .split 4 0x8510526150616051 6 8 (-160892363325204) box26831_8_gram11 box26831_8_gram12
private theorem box26831_8_gram10_checked : box26831_8_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_8_gram10_run box26831_8_gram10_left_eq box26831_8_gram10_right_eq box26831_8_gram11_checked box26831_8_gram12_checked

private def box26831_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram9_right.bind (run row26831Orientation.signs 31 0x82a0a051b586a165a6408510641060515041648054a1a051a16560515041a64054a1a051a1656480a64064106051504154a1a0516480a165a68150616051))).map Grid.toRows)
private def box26831_8_gram13_run0 : Option (Grid 12) := box26831_8_gram13_run0Rows.map Grid.ofRows
private theorem box26831_8_gram13_run0_eq : (box26831_8_gram9_right.bind (run row26831Orientation.signs 31 0x82a0a051b586a165a6408510641060515041648054a1a051a16560515041a64054a1a051a1656480a64064106051504154a1a0516480a165a68150616051)) = box26831_8_gram13_run0 := by decide +kernel

private theorem box26831_8_gram13_run : box26831_8_gram9_right.bind (run row26831Orientation.signs 31 0x82a0a051b586a165a6408510641060515041648054a1a051a16560515041a64054a1a051a1656480a64064106051504154a1a0516480a165a68150616051) = box26831_8_gram13_run0 :=
  box26831_8_gram13_run0_eq

private def box26831_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram13_run0 0 0 6 8 (-160892363325204) false).map Grid.toRows)
private def box26831_8_gram13_left : Option (Grid 12) := box26831_8_gram13_leftRows.map Grid.ofRows
private theorem box26831_8_gram13_left_eq : splitChild? row26831Orientation.signs box26831_8_gram13_run0 0 0 6 8 (-160892363325204) false = box26831_8_gram13_left := by decide +kernel

private def box26831_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram13_run0 0 0 6 8 (-160892363325204) true).map Grid.toRows)
private def box26831_8_gram13_right : Option (Grid 12) := box26831_8_gram13_rightRows.map Grid.ofRows
private theorem box26831_8_gram13_right_eq : splitChild? row26831Orientation.signs box26831_8_gram13_run0 0 0 6 8 (-160892363325204) true = box26831_8_gram13_right := by decide +kernel

private def box26831_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram13_left.bind (run row26831Orientation.signs 12 0x8261218082b6b2533280b563826163802180526082306310))).map Grid.toRows)
private def box26831_8_gram14_run0 : Option (Grid 12) := box26831_8_gram14_run0Rows.map Grid.ofRows
private theorem box26831_8_gram14_run0_eq : (box26831_8_gram13_left.bind (run row26831Orientation.signs 12 0x8261218082b6b2533280b563826163802180526082306310)) = box26831_8_gram14_run0 := by decide +kernel

private theorem box26831_8_gram14_run : box26831_8_gram13_left.bind (run row26831Orientation.signs 12 0x8261218082b6b2533280b563826163802180526082306310) = box26831_8_gram14_run0 :=
  box26831_8_gram14_run0_eq

def box26831_8_gram14 : Tree 12 := .close 12 0x8261218082b6b2533280b563826163802180526082306310
private theorem box26831_8_gram14_checked : box26831_8_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_8_gram14_run (by decide +kernel)

private def box26831_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram13_right.bind (run row26831Orientation.signs 23 0x6021218082506120851082b621655263b253526163215021638032802180823082b6b2533210b586218052608230))).map Grid.toRows)
private def box26831_8_gram15_run0 : Option (Grid 12) := box26831_8_gram15_run0Rows.map Grid.ofRows
private theorem box26831_8_gram15_run0_eq : (box26831_8_gram13_right.bind (run row26831Orientation.signs 23 0x6021218082506120851082b621655263b253526163215021638032802180823082b6b2533210b586218052608230)) = box26831_8_gram15_run0 := by decide +kernel

private theorem box26831_8_gram15_run : box26831_8_gram13_right.bind (run row26831Orientation.signs 23 0x6021218082506120851082b621655263b253526163215021638032802180823082b6b2533210b586218052608230) = box26831_8_gram15_run0 :=
  box26831_8_gram15_run0_eq

def box26831_8_gram15 : Tree 12 := .close 23 0x6021218082506120851082b621655263b253526163215021638032802180823082b6b2533210b586218052608230
private theorem box26831_8_gram15_checked : box26831_8_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram15_run (by decide +kernel)

def box26831_8_gram13 : Tree 12 := .split 31 0x82a0a051b586a165a6408510641060515041648054a1a051a16560515041a64054a1a051a1656480a64064106051504154a1a0516480a165a68150616051 6 8 (-160892363325204) box26831_8_gram14 box26831_8_gram15
private theorem box26831_8_gram13_checked : box26831_8_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_8_gram13_run box26831_8_gram13_left_eq box26831_8_gram13_right_eq box26831_8_gram14_checked box26831_8_gram15_checked

def box26831_8_gram9 : Tree 12 := .split 0 0x0 1 6 (160892363325204) box26831_8_gram10 box26831_8_gram13
private theorem box26831_8_gram9_checked : box26831_8_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_8_gram9_run box26831_8_gram9_left_eq box26831_8_gram9_right_eq box26831_8_gram10_checked box26831_8_gram13_checked

private def box26831_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram8_right.bind (run row26831Orientation.signs 1 0x6051))).map Grid.toRows)
private def box26831_8_gram16_run0 : Option (Grid 12) := box26831_8_gram16_run0Rows.map Grid.ofRows
private theorem box26831_8_gram16_run0_eq : (box26831_8_gram8_right.bind (run row26831Orientation.signs 1 0x6051)) = box26831_8_gram16_run0 := by decide +kernel

private theorem box26831_8_gram16_run : box26831_8_gram8_right.bind (run row26831Orientation.signs 1 0x6051) = box26831_8_gram16_run0 :=
  box26831_8_gram16_run0_eq

private def box26831_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram16_run0 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box26831_8_gram16_left : Option (Grid 12) := box26831_8_gram16_leftRows.map Grid.ofRows
private theorem box26831_8_gram16_left_eq : splitChild? row26831Orientation.signs box26831_8_gram16_run0 0 0 6 8 (-68451477373796) false = box26831_8_gram16_left := by decide +kernel

private def box26831_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram16_run0 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box26831_8_gram16_right : Option (Grid 12) := box26831_8_gram16_rightRows.map Grid.ofRows
private theorem box26831_8_gram16_right_eq : splitChild? row26831Orientation.signs box26831_8_gram16_run0 0 0 6 8 (-68451477373796) true = box26831_8_gram16_right := by decide +kernel

private def box26831_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram16_left.bind (run row26831Orientation.signs 3 0x2180823082b6))).map Grid.toRows)
private def box26831_8_gram17_run0 : Option (Grid 12) := box26831_8_gram17_run0Rows.map Grid.ofRows
private theorem box26831_8_gram17_run0_eq : (box26831_8_gram16_left.bind (run row26831Orientation.signs 3 0x2180823082b6)) = box26831_8_gram17_run0 := by decide +kernel

private theorem box26831_8_gram17_run : box26831_8_gram16_left.bind (run row26831Orientation.signs 3 0x2180823082b6) = box26831_8_gram17_run0 :=
  box26831_8_gram17_run0_eq

private def box26831_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram17_run0 0 0 1 6 (162662439342648) false).map Grid.toRows)
private def box26831_8_gram17_left : Option (Grid 12) := box26831_8_gram17_leftRows.map Grid.ofRows
private theorem box26831_8_gram17_left_eq : splitChild? row26831Orientation.signs box26831_8_gram17_run0 0 0 1 6 (162662439342648) false = box26831_8_gram17_left := by decide +kernel

private def box26831_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_8_gram17_run0 0 0 1 6 (162662439342648) true).map Grid.toRows)
private def box26831_8_gram17_right : Option (Grid 12) := box26831_8_gram17_rightRows.map Grid.ofRows
private theorem box26831_8_gram17_right_eq : splitChild? row26831Orientation.signs box26831_8_gram17_run0 0 0 1 6 (162662439342648) true = box26831_8_gram17_right := by decide +kernel

private def box26831_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram17_left.bind (run row26831Orientation.signs 1 0x8061))).map Grid.toRows)
private def box26831_8_gram18_run0 : Option (Grid 12) := box26831_8_gram18_run0Rows.map Grid.ofRows
private theorem box26831_8_gram18_run0_eq : (box26831_8_gram17_left.bind (run row26831Orientation.signs 1 0x8061)) = box26831_8_gram18_run0 := by decide +kernel

private theorem box26831_8_gram18_run : box26831_8_gram17_left.bind (run row26831Orientation.signs 1 0x8061) = box26831_8_gram18_run0 :=
  box26831_8_gram18_run0_eq

def box26831_8_gram18 : Tree 12 := .close 1 0x8061
private theorem box26831_8_gram18_checked : box26831_8_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box26831_8_gram18_run (by decide +kernel)

private def box26831_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram17_right.bind (run row26831Orientation.signs 9 0x628082508610851052105086608150616051))).map Grid.toRows)
private def box26831_8_gram19_run0 : Option (Grid 12) := box26831_8_gram19_run0Rows.map Grid.ofRows
private theorem box26831_8_gram19_run0_eq : (box26831_8_gram17_right.bind (run row26831Orientation.signs 9 0x628082508610851052105086608150616051)) = box26831_8_gram19_run0 := by decide +kernel

private theorem box26831_8_gram19_run : box26831_8_gram17_right.bind (run row26831Orientation.signs 9 0x628082508610851052105086608150616051) = box26831_8_gram19_run0 :=
  box26831_8_gram19_run0_eq

def box26831_8_gram19 : Tree 12 := .close 9 0x628082508610851052105086608150616051
private theorem box26831_8_gram19_checked : box26831_8_gram19.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram19_run (by decide +kernel)

def box26831_8_gram17 : Tree 12 := .split 3 0x2180823082b6 1 6 (162662439342648) box26831_8_gram18 box26831_8_gram19
private theorem box26831_8_gram17_checked : box26831_8_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box26831_8_gram17_run box26831_8_gram17_left_eq box26831_8_gram17_right_eq box26831_8_gram18_checked box26831_8_gram19_checked

private def box26831_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_8_gram16_right.bind (run row26831Orientation.signs 3 0x806160516180))).map Grid.toRows)
private def box26831_8_gram20_run0 : Option (Grid 12) := box26831_8_gram20_run0Rows.map Grid.ofRows
private theorem box26831_8_gram20_run0_eq : (box26831_8_gram16_right.bind (run row26831Orientation.signs 3 0x806160516180)) = box26831_8_gram20_run0 := by decide +kernel

private theorem box26831_8_gram20_run : box26831_8_gram16_right.bind (run row26831Orientation.signs 3 0x806160516180) = box26831_8_gram20_run0 :=
  box26831_8_gram20_run0_eq

def box26831_8_gram20 : Tree 12 := .close 3 0x806160516180
private theorem box26831_8_gram20_checked : box26831_8_gram20.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box26831_8_gram20_run (by decide +kernel)

def box26831_8_gram16 : Tree 12 := .split 1 0x6051 6 8 (-68451477373796) box26831_8_gram17 box26831_8_gram20
private theorem box26831_8_gram16_checked : box26831_8_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box26831_8_gram16_run box26831_8_gram16_left_eq box26831_8_gram16_right_eq box26831_8_gram17_checked box26831_8_gram20_checked

def box26831_8_gram8 : Tree 12 := .split 0 0x0 6 8 (-114671920349500) box26831_8_gram9 box26831_8_gram16
private theorem box26831_8_gram8_checked : box26831_8_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_8_gram8_run box26831_8_gram8_left_eq box26831_8_gram8_right_eq box26831_8_gram9_checked box26831_8_gram16_checked

def box26831_8_gram0 : Tree 12 := .split 16 0x2130321021308510321050412130321054a1a081a184b493b183b08380438041 1 6 (114671920349500) box26831_8_gram1 box26831_8_gram8
private theorem box26831_8_gram0_checked : box26831_8_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_8_start = true :=
  Tree.checkToFrom_split_eq box26831_8_gram0_run box26831_8_gram0_left_eq box26831_8_gram0_right_eq box26831_8_gram1_checked box26831_8_gram8_checked

def box26831_8 : CoherenceTree 12 := .box box26831_8_gram0

theorem box26831_8_checked : box26831_8.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26831_8_gram0)
    box26831_8_start_eq box26831_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
