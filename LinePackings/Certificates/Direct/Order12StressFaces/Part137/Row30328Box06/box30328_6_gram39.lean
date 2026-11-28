module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_6_gram39_run0 : Option (Grid 12) := box30328_6_gram39_run0Rows.map Grid.ofRows
private theorem box30328_6_gram39_run0_eq : (box30328_6_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_6_gram39_run0 := by decide +kernel

private theorem box30328_6_gram39_run : box30328_6_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_6_gram39_run0 :=
  box30328_6_gram39_run0_eq

private def box30328_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram39_run0 0 0 5 7 (-114472601795383) false).map Grid.toRows)
private def box30328_6_gram39_left : Option (Grid 12) := box30328_6_gram39_leftRows.map Grid.ofRows
private theorem box30328_6_gram39_left_eq : splitChild? row30328Orientation.signs box30328_6_gram39_run0 0 0 5 7 (-114472601795383) false = box30328_6_gram39_left := by decide +kernel

private def box30328_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram39_run0 0 0 5 7 (-114472601795383) true).map Grid.toRows)
private def box30328_6_gram39_right : Option (Grid 12) := box30328_6_gram39_rightRows.map Grid.ofRows
private theorem box30328_6_gram39_right_eq : splitChild? row30328Orientation.signs box30328_6_gram39_run0 0 0 5 7 (-114472601795383) true = box30328_6_gram39_right := by decide +kernel

private def box30328_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram39_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_6_gram40_run0 : Option (Grid 12) := box30328_6_gram40_run0Rows.map Grid.ofRows
private theorem box30328_6_gram40_run0_eq : (box30328_6_gram39_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_6_gram40_run0 := by decide +kernel

private theorem box30328_6_gram40_run : box30328_6_gram39_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_6_gram40_run0 :=
  box30328_6_gram40_run0_eq

private def box30328_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram40_run0 0 0 0 5 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram40_left : Option (Grid 12) := box30328_6_gram40_leftRows.map Grid.ofRows
private theorem box30328_6_gram40_left_eq : splitChild? row30328Orientation.signs box30328_6_gram40_run0 0 0 0 5 (63891426070676) false = box30328_6_gram40_left := by decide +kernel

private def box30328_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram40_run0 0 0 0 5 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram40_right : Option (Grid 12) := box30328_6_gram40_rightRows.map Grid.ofRows
private theorem box30328_6_gram40_right_eq : splitChild? row30328Orientation.signs box30328_6_gram40_run0 0 0 0 5 (63891426070676) true = box30328_6_gram40_right := by decide +kernel

private def box30328_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram40_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150))).map Grid.toRows)
private def box30328_6_gram41_run0 : Option (Grid 12) := box30328_6_gram41_run0Rows.map Grid.ofRows
private theorem box30328_6_gram41_run0_eq : (box30328_6_gram40_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150)) = box30328_6_gram41_run0 := by decide +kernel

private theorem box30328_6_gram41_run : box30328_6_gram40_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150) = box30328_6_gram41_run0 :=
  box30328_6_gram41_run0_eq

private def box30328_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram41_run0 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram41_left : Option (Grid 12) := box30328_6_gram41_leftRows.map Grid.ofRows
private theorem box30328_6_gram41_left_eq : splitChild? row30328Orientation.signs box30328_6_gram41_run0 0 0 0 7 (158017747898744) false = box30328_6_gram41_left := by decide +kernel

private def box30328_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram41_run0 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram41_right : Option (Grid 12) := box30328_6_gram41_rightRows.map Grid.ofRows
private theorem box30328_6_gram41_right_eq : splitChild? row30328Orientation.signs box30328_6_gram41_run0 0 0 0 7 (158017747898744) true = box30328_6_gram41_right := by decide +kernel

private def box30328_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram41_left.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150))).map Grid.toRows)
private def box30328_6_gram42_run0 : Option (Grid 12) := box30328_6_gram42_run0Rows.map Grid.ofRows
private theorem box30328_6_gram42_run0_eq : (box30328_6_gram41_left.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150)) = box30328_6_gram42_run0 := by decide +kernel

private theorem box30328_6_gram42_run : box30328_6_gram41_left.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150) = box30328_6_gram42_run0 :=
  box30328_6_gram42_run0_eq

private def box30328_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram42_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram42_left : Option (Grid 12) := box30328_6_gram42_leftRows.map Grid.ofRows
private theorem box30328_6_gram42_left_eq : splitChild? row30328Orientation.signs box30328_6_gram42_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram42_left := by decide +kernel

private def box30328_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram42_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram42_right : Option (Grid 12) := box30328_6_gram42_rightRows.map Grid.ofRows
private theorem box30328_6_gram42_right_eq : splitChild? row30328Orientation.signs box30328_6_gram42_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram42_right := by decide +kernel

private def box30328_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram42_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_6_gram43_run0 : Option (Grid 12) := box30328_6_gram43_run0Rows.map Grid.ofRows
private theorem box30328_6_gram43_run0_eq : (box30328_6_gram42_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_6_gram43_run0 := by decide +kernel

private theorem box30328_6_gram43_run : box30328_6_gram42_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_6_gram43_run0 :=
  box30328_6_gram43_run0_eq

private def box30328_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram43_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram43_left : Option (Grid 12) := box30328_6_gram43_leftRows.map Grid.ofRows
private theorem box30328_6_gram43_left_eq : splitChild? row30328Orientation.signs box30328_6_gram43_run0 0 0 0 7 (134486167441727) false = box30328_6_gram43_left := by decide +kernel

private def box30328_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram43_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram43_right : Option (Grid 12) := box30328_6_gram43_rightRows.map Grid.ofRows
private theorem box30328_6_gram43_right_eq : splitChild? row30328Orientation.signs box30328_6_gram43_run0 0 0 0 7 (134486167441727) true = box30328_6_gram43_right := by decide +kernel

private def box30328_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram43_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_6_gram44_run0 : Option (Grid 12) := box30328_6_gram44_run0Rows.map Grid.ofRows
private theorem box30328_6_gram44_run0_eq : (box30328_6_gram43_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250)) = box30328_6_gram44_run0 := by decide +kernel

private theorem box30328_6_gram44_run : box30328_6_gram43_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250) = box30328_6_gram44_run0 :=
  box30328_6_gram44_run0_eq

def box30328_6_gram44 : Tree 12 := .close 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250
private theorem box30328_6_gram44_checked : box30328_6_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram44_run (by decide +kernel)

private def box30328_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram43_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_6_gram45_run0 : Option (Grid 12) := box30328_6_gram45_run0Rows.map Grid.ofRows
private theorem box30328_6_gram45_run0_eq : (box30328_6_gram43_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230)) = box30328_6_gram45_run0 := by decide +kernel

private theorem box30328_6_gram45_run : box30328_6_gram43_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230) = box30328_6_gram45_run0 :=
  box30328_6_gram45_run0_eq

def box30328_6_gram45 : Tree 12 := .close 17 0x5320321053b731b771a5b3a0a12071203120b073a073b3a2a372a072327072507230
private theorem box30328_6_gram45_checked : box30328_6_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram45_run (by decide +kernel)

def box30328_6_gram43 : Tree 12 := .split 1 0xba75 0 7 (134486167441727) box30328_6_gram44 box30328_6_gram45
private theorem box30328_6_gram43_checked : box30328_6_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram43_run box30328_6_gram43_left_eq box30328_6_gram43_right_eq box30328_6_gram44_checked box30328_6_gram45_checked

private theorem box30328_6_gram46_run : box30328_6_gram42_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram42_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram42_right

private def box30328_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram42_right 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram46_left : Option (Grid 12) := box30328_6_gram46_leftRows.map Grid.ofRows
private theorem box30328_6_gram46_left_eq : splitChild? row30328Orientation.signs box30328_6_gram42_right 0 0 0 7 (134486167441727) false = box30328_6_gram46_left := by decide +kernel

private def box30328_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram42_right 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram46_right : Option (Grid 12) := box30328_6_gram46_rightRows.map Grid.ofRows
private theorem box30328_6_gram46_right_eq : splitChild? row30328Orientation.signs box30328_6_gram42_right 0 0 0 7 (134486167441727) true = box30328_6_gram46_right := by decide +kernel

private def box30328_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram46_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_6_gram47_run0 : Option (Grid 12) := box30328_6_gram47_run0Rows.map Grid.ofRows
private theorem box30328_6_gram47_run0_eq : (box30328_6_gram46_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_6_gram47_run0 := by decide +kernel

private theorem box30328_6_gram47_run : box30328_6_gram46_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_6_gram47_run0 :=
  box30328_6_gram47_run0_eq

def box30328_6_gram47 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_6_gram47_checked : box30328_6_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram47_run (by decide +kernel)

private def box30328_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram46_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_6_gram48_run0 : Option (Grid 12) := box30328_6_gram48_run0Rows.map Grid.ofRows
private theorem box30328_6_gram48_run0_eq : (box30328_6_gram46_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230)) = box30328_6_gram48_run0 := by decide +kernel

private theorem box30328_6_gram48_run : box30328_6_gram46_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230) = box30328_6_gram48_run0 :=
  box30328_6_gram48_run0_eq

def box30328_6_gram48 : Tree 12 := .close 8 0x7530532053a732a7a372327072507230
private theorem box30328_6_gram48_checked : box30328_6_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram48_run (by decide +kernel)

def box30328_6_gram46 : Tree 12 := .split 0 0x0 0 7 (134486167441727) box30328_6_gram47 box30328_6_gram48
private theorem box30328_6_gram46_checked : box30328_6_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram46_run box30328_6_gram46_left_eq box30328_6_gram46_right_eq box30328_6_gram47_checked box30328_6_gram48_checked

def box30328_6_gram42 : Tree 12 := .split 7 0x5021215050212150a05250212150 5 7 (-159776755304081) box30328_6_gram43 box30328_6_gram46
private theorem box30328_6_gram42_checked : box30328_6_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram42_run box30328_6_gram42_left_eq box30328_6_gram42_right_eq box30328_6_gram43_checked box30328_6_gram46_checked

private def box30328_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram41_right.bind (run row30328Orientation.signs 17 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a67272507230))).map Grid.toRows)
private def box30328_6_gram49_run0 : Option (Grid 12) := box30328_6_gram49_run0Rows.map Grid.ofRows
private theorem box30328_6_gram49_run0_eq : (box30328_6_gram41_right.bind (run row30328Orientation.signs 17 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a67272507230)) = box30328_6_gram49_run0 := by decide +kernel

private theorem box30328_6_gram49_run : box30328_6_gram41_right.bind (run row30328Orientation.signs 17 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a67272507230) = box30328_6_gram49_run0 :=
  box30328_6_gram49_run0_eq

def box30328_6_gram49 : Tree 12 := .close 17 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a67272507230
private theorem box30328_6_gram49_checked : box30328_6_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram49_run (by decide +kernel)

def box30328_6_gram41 : Tree 12 := .split 7 0x5021215050212150b05150212150 0 7 (158017747898744) box30328_6_gram42 box30328_6_gram49
private theorem box30328_6_gram41_checked : box30328_6_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram41_run box30328_6_gram41_left_eq box30328_6_gram41_right_eq box30328_6_gram42_checked box30328_6_gram49_checked

private theorem box30328_6_gram50_run : box30328_6_gram40_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram40_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram40_right

private def box30328_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram40_right 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram50_left : Option (Grid 12) := box30328_6_gram50_leftRows.map Grid.ofRows
private theorem box30328_6_gram50_left_eq : splitChild? row30328Orientation.signs box30328_6_gram40_right 0 0 0 7 (158017747898744) false = box30328_6_gram50_left := by decide +kernel

private def box30328_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram40_right 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram50_right : Option (Grid 12) := box30328_6_gram50_rightRows.map Grid.ofRows
private theorem box30328_6_gram50_right_eq : splitChild? row30328Orientation.signs box30328_6_gram40_right 0 0 0 7 (158017747898744) true = box30328_6_gram50_right := by decide +kernel

private def box30328_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram50_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_6_gram51_run0 : Option (Grid 12) := box30328_6_gram51_run0Rows.map Grid.ofRows
private theorem box30328_6_gram51_run0_eq : (box30328_6_gram50_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_6_gram51_run0 := by decide +kernel

private theorem box30328_6_gram51_run : box30328_6_gram50_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_6_gram51_run0 :=
  box30328_6_gram51_run0_eq

private def box30328_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram51_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram51_left : Option (Grid 12) := box30328_6_gram51_leftRows.map Grid.ofRows
private theorem box30328_6_gram51_left_eq : splitChild? row30328Orientation.signs box30328_6_gram51_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram51_left := by decide +kernel

private def box30328_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram51_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram51_right : Option (Grid 12) := box30328_6_gram51_rightRows.map Grid.ofRows
private theorem box30328_6_gram51_right_eq : splitChild? row30328Orientation.signs box30328_6_gram51_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram51_right := by decide +kernel

private def box30328_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram51_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_6_gram52_run0 : Option (Grid 12) := box30328_6_gram52_run0Rows.map Grid.ofRows
private theorem box30328_6_gram52_run0_eq : (box30328_6_gram51_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_6_gram52_run0 := by decide +kernel

private theorem box30328_6_gram52_run : box30328_6_gram51_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_6_gram52_run0 :=
  box30328_6_gram52_run0_eq

private def box30328_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram52_run0 0 0 0 5 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram52_left : Option (Grid 12) := box30328_6_gram52_leftRows.map Grid.ofRows
private theorem box30328_6_gram52_left_eq : splitChild? row30328Orientation.signs box30328_6_gram52_run0 0 0 0 5 (87423006527693) false = box30328_6_gram52_left := by decide +kernel

private def box30328_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram52_run0 0 0 0 5 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram52_right : Option (Grid 12) := box30328_6_gram52_rightRows.map Grid.ofRows
private theorem box30328_6_gram52_right_eq : splitChild? row30328Orientation.signs box30328_6_gram52_run0 0 0 0 5 (87423006527693) true = box30328_6_gram52_right := by decide +kernel

private def box30328_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram52_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_6_gram53_run0 : Option (Grid 12) := box30328_6_gram53_run0Rows.map Grid.ofRows
private theorem box30328_6_gram53_run0_eq : (box30328_6_gram52_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_6_gram53_run0 := by decide +kernel

private theorem box30328_6_gram53_run : box30328_6_gram52_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_6_gram53_run0 :=
  box30328_6_gram53_run0_eq

private def box30328_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram53_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram53_left : Option (Grid 12) := box30328_6_gram53_leftRows.map Grid.ofRows
private theorem box30328_6_gram53_left_eq : splitChild? row30328Orientation.signs box30328_6_gram53_run0 0 0 0 7 (134486167441727) false = box30328_6_gram53_left := by decide +kernel

private def box30328_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram53_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram53_right : Option (Grid 12) := box30328_6_gram53_rightRows.map Grid.ofRows
private theorem box30328_6_gram53_right_eq : splitChild? row30328Orientation.signs box30328_6_gram53_run0 0 0 0 7 (134486167441727) true = box30328_6_gram53_right := by decide +kernel

private theorem box30328_6_gram54_run : box30328_6_gram53_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram53_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram53_left

private def box30328_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram53_left 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram54_left : Option (Grid 12) := box30328_6_gram54_leftRows.map Grid.ofRows
private theorem box30328_6_gram54_left_eq : splitChild? row30328Orientation.signs box30328_6_gram53_left 0 0 5 7 (-182428832058430) false = box30328_6_gram54_left := by decide +kernel

private def box30328_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram53_left 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram54_right : Option (Grid 12) := box30328_6_gram54_rightRows.map Grid.ofRows
private theorem box30328_6_gram54_right_eq : splitChild? row30328Orientation.signs box30328_6_gram53_left 0 0 5 7 (-182428832058430) true = box30328_6_gram54_right := by decide +kernel

private def box30328_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram54_left.bind (run row30328Orientation.signs 32 0x65836372763265325320321063b853b731b772b571a58653637265b0a1b0b3a0713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270))).map Grid.toRows)
private def box30328_6_gram55_run0 : Option (Grid 12) := box30328_6_gram55_run0Rows.map Grid.ofRows
private theorem box30328_6_gram55_run0_eq : (box30328_6_gram54_left.bind (run row30328Orientation.signs 32 0x65836372763265325320321063b853b731b772b571a58653637265b0a1b0b3a0713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270)) = box30328_6_gram55_run0 := by decide +kernel

private def box30328_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram55_run0.bind (run row30328Orientation.signs 10 0x65836372763265325320321063b853b731b772b5))).map Grid.toRows)
private def box30328_6_gram55_run32 : Option (Grid 12) := box30328_6_gram55_run32Rows.map Grid.ofRows
private theorem box30328_6_gram55_run32_eq : (box30328_6_gram55_run0.bind (run row30328Orientation.signs 10 0x65836372763265325320321063b853b731b772b5)) = box30328_6_gram55_run32 := by decide +kernel

private theorem box30328_6_gram55_run : box30328_6_gram54_left.bind (run row30328Orientation.signs 42 0x65836372763265325320321063b853b731b772b571a58653637265b0a1b0b3a0713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270) = box30328_6_gram55_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x65836372763265325320321063b853b731b772b571a58653637265b0a1b0b3a0713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270 box30328_6_gram55_run0_eq (box30328_6_gram55_run32_eq)

def box30328_6_gram55 : Tree 12 := .close 42 0x65836372763265325320321063b853b731b772b571a58653637265b0a1b0b3a0713053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270
private theorem box30328_6_gram55_checked : box30328_6_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram55_run (by decide +kernel)

private def box30328_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram54_right.bind (run row30328Orientation.signs 32 0x537075305320321053b731b770b571a5b075b073b352b052a1b0713053203120b210321053b731b7b073b3a0a372a072b0523270712072b5b073b3a03120b21071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram56_run0 : Option (Grid 12) := box30328_6_gram56_run0Rows.map Grid.ofRows
private theorem box30328_6_gram56_run0_eq : (box30328_6_gram54_right.bind (run row30328Orientation.signs 32 0x537075305320321053b731b770b571a5b075b073b352b052a1b0713053203120b210321053b731b7b073b3a0a372a072b0523270712072b5b073b3a03120b21071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_6_gram56_run0 := by decide +kernel

private def box30328_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram56_run0.bind (run row30328Orientation.signs 12 0x537075305320321053b731b770b571a5b075b073b352b052))).map Grid.toRows)
private def box30328_6_gram56_run32 : Option (Grid 12) := box30328_6_gram56_run32Rows.map Grid.ofRows
private theorem box30328_6_gram56_run32_eq : (box30328_6_gram56_run0.bind (run row30328Orientation.signs 12 0x537075305320321053b731b770b571a5b075b073b352b052)) = box30328_6_gram56_run32 := by decide +kernel

private theorem box30328_6_gram56_run : box30328_6_gram54_right.bind (run row30328Orientation.signs 44 0x537075305320321053b731b770b571a5b075b073b352b052a1b0713053203120b210321053b731b7b073b3a0a372a072b0523270712072b5b073b3a03120b21071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_6_gram56_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x537075305320321053b731b770b571a5b075b073b352b052a1b0713053203120b210321053b731b7b073b3a0a372a072b0523270712072b5b073b3a03120b21071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_6_gram56_run0_eq (box30328_6_gram56_run32_eq)

def box30328_6_gram56 : Tree 12 := .close 44 0x537075305320321053b731b770b571a5b075b073b352b052a1b0713053203120b210321053b731b7b073b3a0a372a072b0523270712072b5b073b3a03120b21071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_6_gram56_checked : box30328_6_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram56_run (by decide +kernel)

def box30328_6_gram54 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram55 box30328_6_gram56
private theorem box30328_6_gram54_checked : box30328_6_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram54_run box30328_6_gram54_left_eq box30328_6_gram54_right_eq box30328_6_gram55_checked box30328_6_gram56_checked

private def box30328_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram53_right.bind (run row30328Orientation.signs 32 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0637072b5b0736073b052b3a07120b21063b853b7b073a372a0726072b052b3a072a0865053203120b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_6_gram57_run0 : Option (Grid 12) := box30328_6_gram57_run0Rows.map Grid.ofRows
private theorem box30328_6_gram57_run0_eq : (box30328_6_gram53_right.bind (run row30328Orientation.signs 32 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0637072b5b0736073b052b3a07120b21063b853b7b073a372a0726072b052b3a072a0865053203120b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_6_gram57_run0 := by decide +kernel

private def box30328_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram57_run0.bind (run row30328Orientation.signs 16 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0))).map Grid.toRows)
private def box30328_6_gram57_run32 : Option (Grid 12) := box30328_6_gram57_run32Rows.map Grid.ofRows
private theorem box30328_6_gram57_run32_eq : (box30328_6_gram57_run0.bind (run row30328Orientation.signs 16 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0)) = box30328_6_gram57_run32 := by decide +kernel

private theorem box30328_6_gram57_run : box30328_6_gram53_right.bind (run row30328Orientation.signs 48 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0637072b5b0736073b052b3a07120b21063b853b7b073a372a0726072b052b3a072a0865053203120b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_6_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0637072b5b0736073b052b3a07120b21063b853b7b073a372a0726072b052b3a072a0865053203120b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_6_gram57_run0_eq (box30328_6_gram57_run32_eq)

def box30328_6_gram57 : Tree 12 := .close 48 0x706363726072763272607630321063b831b771a5865360727562a13265b0b3a0637072b5b0736073b052b3a07120b21063b853b7b073a372a0726072b052b3a072a0865053203120b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_6_gram57_checked : box30328_6_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram57_run (by decide +kernel)

def box30328_6_gram53 : Tree 12 := .split 2 0xb0522150 0 7 (134486167441727) box30328_6_gram54 box30328_6_gram57
private theorem box30328_6_gram53_checked : box30328_6_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram53_run box30328_6_gram53_left_eq box30328_6_gram53_right_eq box30328_6_gram54_checked box30328_6_gram57_checked

private def box30328_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram52_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_6_gram58_run0 : Option (Grid 12) := box30328_6_gram58_run0Rows.map Grid.ofRows
private theorem box30328_6_gram58_run0_eq : (box30328_6_gram52_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_6_gram58_run0 := by decide +kernel

private theorem box30328_6_gram58_run : box30328_6_gram52_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_6_gram58_run0 :=
  box30328_6_gram58_run0_eq

private def box30328_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram58_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram58_left : Option (Grid 12) := box30328_6_gram58_leftRows.map Grid.ofRows
private theorem box30328_6_gram58_left_eq : splitChild? row30328Orientation.signs box30328_6_gram58_run0 0 0 0 7 (134486167441727) false = box30328_6_gram58_left := by decide +kernel

private def box30328_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram58_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram58_right : Option (Grid 12) := box30328_6_gram58_rightRows.map Grid.ofRows
private theorem box30328_6_gram58_right_eq : splitChild? row30328Orientation.signs box30328_6_gram58_run0 0 0 0 7 (134486167441727) true = box30328_6_gram58_right := by decide +kernel

private def box30328_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram58_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_6_gram59_run0 : Option (Grid 12) := box30328_6_gram59_run0Rows.map Grid.ofRows
private theorem box30328_6_gram59_run0_eq : (box30328_6_gram58_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_6_gram59_run0 := by decide +kernel

private theorem box30328_6_gram59_run : box30328_6_gram58_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_6_gram59_run0 :=
  box30328_6_gram59_run0_eq

private def box30328_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram59_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram59_left : Option (Grid 12) := box30328_6_gram59_leftRows.map Grid.ofRows
private theorem box30328_6_gram59_left_eq : splitChild? row30328Orientation.signs box30328_6_gram59_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram59_left := by decide +kernel

private def box30328_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram59_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram59_right : Option (Grid 12) := box30328_6_gram59_rightRows.map Grid.ofRows
private theorem box30328_6_gram59_right_eq : splitChild? row30328Orientation.signs box30328_6_gram59_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram59_right := by decide +kernel

private def box30328_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram59_left.bind (run row30328Orientation.signs 32 0x86536372536276326532321063b872b531a565838653a372637265b05320b210321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram60_run0 : Option (Grid 12) := box30328_6_gram60_run0Rows.map Grid.ofRows
private theorem box30328_6_gram60_run0_eq : (box30328_6_gram59_left.bind (run row30328Orientation.signs 32 0x86536372536276326532321063b872b531a565838653a372637265b05320b210321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_6_gram60_run0 := by decide +kernel

private def box30328_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram60_run0.bind (run row30328Orientation.signs 6 0x865363725362763265323210))).map Grid.toRows)
private def box30328_6_gram60_run32 : Option (Grid 12) := box30328_6_gram60_run32Rows.map Grid.ofRows
private theorem box30328_6_gram60_run32_eq : (box30328_6_gram60_run0.bind (run row30328Orientation.signs 6 0x865363725362763265323210)) = box30328_6_gram60_run32 := by decide +kernel

private theorem box30328_6_gram60_run : box30328_6_gram59_left.bind (run row30328Orientation.signs 38 0x86536372536276326532321063b872b531a565838653a372637265b05320b210321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_6_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x86536372536276326532321063b872b531a565838653a372637265b05320b210321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_6_gram60_run0_eq (box30328_6_gram60_run32_eq)

def box30328_6_gram60 : Tree 12 := .close 38 0x86536372536276326532321063b872b531a565838653a372637265b05320b210321063b853b731b772b571a5b073a1b0b3a08650b210b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_6_gram60_checked : box30328_6_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram60_run (by decide +kernel)

private def box30328_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram59_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b21031b771a5b0736572a072a1b0b3a072b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram61_run0 : Option (Grid 12) := box30328_6_gram61_run0Rows.map Grid.ofRows
private theorem box30328_6_gram61_run0_eq : (box30328_6_gram59_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b21031b771a5b0736572a072a1b0b3a072b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_6_gram61_run0 := by decide +kernel

private def box30328_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram61_run0.bind (run row30328Orientation.signs 24 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b210))).map Grid.toRows)
private def box30328_6_gram61_run32 : Option (Grid 12) := box30328_6_gram61_run32Rows.map Grid.ofRows
private theorem box30328_6_gram61_run32_eq : (box30328_6_gram61_run0.bind (run row30328Orientation.signs 24 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b210)) = box30328_6_gram61_run32 := by decide +kernel

private theorem box30328_6_gram61_run : box30328_6_gram59_right.bind (run row30328Orientation.signs 56 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b21031b771a5b0736572a072a1b0b3a072b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_6_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b21031b771a5b0736572a072a1b0b3a072b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_6_gram61_run0_eq (box30328_6_gram61_run32_eq)

def box30328_6_gram61 : Tree 12 := .close 56 0x327676b572b56385b26565838653637265b05320b210321063b853b731b772b571a5b0736072a1b086507130b310b21031b771a5b0736572a072a1b0b3a072b5b073a372a0726072b052b3a03270b21072b5b073b052b3a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_6_gram61_checked : box30328_6_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram61_run (by decide +kernel)

def box30328_6_gram59 : Tree 12 := .split 1 0x7120 5 7 (-182428832058430) box30328_6_gram60 box30328_6_gram61
private theorem box30328_6_gram59_checked : box30328_6_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram59_run box30328_6_gram59_left_eq box30328_6_gram59_right_eq box30328_6_gram60_checked box30328_6_gram61_checked

private def box30328_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram58_right.bind (run row30328Orientation.signs 30 0x706363b8b3a0865065206073a372a072b052605272a0b21063b8b0736572a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_6_gram62_run0 : Option (Grid 12) := box30328_6_gram62_run0Rows.map Grid.ofRows
private theorem box30328_6_gram62_run0_eq : (box30328_6_gram58_right.bind (run row30328Orientation.signs 30 0x706363b8b3a0865065206073a372a072b052605272a0b21063b8b0736572a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230)) = box30328_6_gram62_run0 := by decide +kernel

private theorem box30328_6_gram62_run : box30328_6_gram58_right.bind (run row30328Orientation.signs 30 0x706363b8b3a0865065206073a372a072b052605272a0b21063b8b0736572a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230) = box30328_6_gram62_run0 :=
  box30328_6_gram62_run0_eq

def box30328_6_gram62 : Tree 12 := .close 30 0x706363b8b3a0865065206073a372a072b052605272a0b21063b8b0736572a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_6_gram62_checked : box30328_6_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram62_run (by decide +kernel)

def box30328_6_gram58 : Tree 12 := .split 3 0x3120b0522150 0 7 (134486167441727) box30328_6_gram59 box30328_6_gram62
private theorem box30328_6_gram58_checked : box30328_6_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram58_run box30328_6_gram58_left_eq box30328_6_gram58_right_eq box30328_6_gram59_checked box30328_6_gram62_checked

def box30328_6_gram52 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (87423006527693) box30328_6_gram53 box30328_6_gram58
private theorem box30328_6_gram52_checked : box30328_6_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram52_run box30328_6_gram52_left_eq box30328_6_gram52_right_eq box30328_6_gram53_checked box30328_6_gram58_checked

private def box30328_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram51_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_6_gram63_run0 : Option (Grid 12) := box30328_6_gram63_run0Rows.map Grid.ofRows
private theorem box30328_6_gram63_run0_eq : (box30328_6_gram51_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_6_gram63_run0 := by decide +kernel

private theorem box30328_6_gram63_run : box30328_6_gram51_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_6_gram63_run0 :=
  box30328_6_gram63_run0_eq

private def box30328_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram63_run0 0 0 0 5 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram63_left : Option (Grid 12) := box30328_6_gram63_leftRows.map Grid.ofRows
private theorem box30328_6_gram63_left_eq : splitChild? row30328Orientation.signs box30328_6_gram63_run0 0 0 0 5 (87423006527693) false = box30328_6_gram63_left := by decide +kernel

private def box30328_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram63_run0 0 0 0 5 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram63_right : Option (Grid 12) := box30328_6_gram63_rightRows.map Grid.ofRows
private theorem box30328_6_gram63_right_eq : splitChild? row30328Orientation.signs box30328_6_gram63_run0 0 0 0 5 (87423006527693) true = box30328_6_gram63_right := by decide +kernel

private def box30328_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_6_gram64_run0 : Option (Grid 12) := box30328_6_gram64_run0Rows.map Grid.ofRows
private theorem box30328_6_gram64_run0_eq : (box30328_6_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_6_gram64_run0 := by decide +kernel

private theorem box30328_6_gram64_run : box30328_6_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_6_gram64_run0 :=
  box30328_6_gram64_run0_eq

private def box30328_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram64_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram64_left : Option (Grid 12) := box30328_6_gram64_leftRows.map Grid.ofRows
private theorem box30328_6_gram64_left_eq : splitChild? row30328Orientation.signs box30328_6_gram64_run0 0 0 0 7 (134486167441727) false = box30328_6_gram64_left := by decide +kernel

private def box30328_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram64_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram64_right : Option (Grid 12) := box30328_6_gram64_rightRows.map Grid.ofRows
private theorem box30328_6_gram64_right_eq : splitChild? row30328Orientation.signs box30328_6_gram64_run0 0 0 0 7 (134486167441727) true = box30328_6_gram64_right := by decide +kernel

private def box30328_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram64_left.bind (run row30328Orientation.signs 32 0x537075305320321031b753a7b3a5a37232705320721071a572a03270a1b753a771a5a372a072a05172a071203120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a03270))).map Grid.toRows)
private def box30328_6_gram65_run0 : Option (Grid 12) := box30328_6_gram65_run0Rows.map Grid.ofRows
private theorem box30328_6_gram65_run0_eq : (box30328_6_gram64_left.bind (run row30328Orientation.signs 32 0x537075305320321031b753a7b3a5a37232705320721071a572a03270a1b753a771a5a372a072a05172a071203120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a03270)) = box30328_6_gram65_run0 := by decide +kernel

private def box30328_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram65_run0.bind (run row30328Orientation.signs 5 0x537075305320321031b7))).map Grid.toRows)
private def box30328_6_gram65_run32 : Option (Grid 12) := box30328_6_gram65_run32Rows.map Grid.ofRows
private theorem box30328_6_gram65_run32_eq : (box30328_6_gram65_run0.bind (run row30328Orientation.signs 5 0x537075305320321031b7)) = box30328_6_gram65_run32 := by decide +kernel

private theorem box30328_6_gram65_run : box30328_6_gram64_left.bind (run row30328Orientation.signs 37 0x537075305320321031b753a7b3a5a37232705320721071a572a03270a1b753a771a5a372a072a05172a071203120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a03270) = box30328_6_gram65_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x537075305320321031b753a7b3a5a37232705320721071a572a03270a1b753a771a5a372a072a05172a071203120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a03270 box30328_6_gram65_run0_eq (box30328_6_gram65_run32_eq)

def box30328_6_gram65 : Tree 12 := .close 37 0x537075305320321031b753a7b3a5a37232705320721071a572a03270a1b753a771a5a372a072a05172a071203120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a03270
private theorem box30328_6_gram65_checked : box30328_6_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram65_run (by decide +kernel)

private def box30328_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a0327053203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a0737230))).map Grid.toRows)
private def box30328_6_gram66_run0 : Option (Grid 12) := box30328_6_gram66_run0Rows.map Grid.ofRows
private theorem box30328_6_gram66_run0_eq : (box30328_6_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a0327053203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a0737230)) = box30328_6_gram66_run0 := by decide +kernel

private theorem box30328_6_gram66_run : box30328_6_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a0327053203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a0737230) = box30328_6_gram66_run0 :=
  box30328_6_gram66_run0_eq

def box30328_6_gram66 : Tree 12 := .close 31 0x50737053537075305320321053b731b7b3a571a5a37272a0327053203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a0737230
private theorem box30328_6_gram66_checked : box30328_6_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram66_run (by decide +kernel)

def box30328_6_gram64 : Tree 12 := .split 2 0xa0b52150 0 7 (134486167441727) box30328_6_gram65 box30328_6_gram66
private theorem box30328_6_gram64_checked : box30328_6_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram64_run box30328_6_gram64_left_eq box30328_6_gram64_right_eq box30328_6_gram65_checked box30328_6_gram66_checked

private def box30328_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram63_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_6_gram67_run0 : Option (Grid 12) := box30328_6_gram67_run0Rows.map Grid.ofRows
private theorem box30328_6_gram67_run0_eq : (box30328_6_gram63_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_6_gram67_run0 := by decide +kernel

private theorem box30328_6_gram67_run : box30328_6_gram63_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_6_gram67_run0 :=
  box30328_6_gram67_run0_eq

private def box30328_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram67_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram67_left : Option (Grid 12) := box30328_6_gram67_leftRows.map Grid.ofRows
private theorem box30328_6_gram67_left_eq : splitChild? row30328Orientation.signs box30328_6_gram67_run0 0 0 0 7 (134486167441727) false = box30328_6_gram67_left := by decide +kernel

private def box30328_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram67_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram67_right : Option (Grid 12) := box30328_6_gram67_rightRows.map Grid.ofRows
private theorem box30328_6_gram67_right_eq : splitChild? row30328Orientation.signs box30328_6_gram67_run0 0 0 0 7 (134486167441727) true = box30328_6_gram67_right := by decide +kernel

private def box30328_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram67_left.bind (run row30328Orientation.signs 10 0xa1b771a5a07272a0a1b7a07272a07120a07272a0))).map Grid.toRows)
private def box30328_6_gram68_run0 : Option (Grid 12) := box30328_6_gram68_run0Rows.map Grid.ofRows
private theorem box30328_6_gram68_run0_eq : (box30328_6_gram67_left.bind (run row30328Orientation.signs 10 0xa1b771a5a07272a0a1b7a07272a07120a07272a0)) = box30328_6_gram68_run0 := by decide +kernel

private theorem box30328_6_gram68_run : box30328_6_gram67_left.bind (run row30328Orientation.signs 10 0xa1b771a5a07272a0a1b7a07272a07120a07272a0) = box30328_6_gram68_run0 :=
  box30328_6_gram68_run0_eq

private def box30328_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram68_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram68_left : Option (Grid 12) := box30328_6_gram68_leftRows.map Grid.ofRows
private theorem box30328_6_gram68_left_eq : splitChild? row30328Orientation.signs box30328_6_gram68_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram68_left := by decide +kernel

private def box30328_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram68_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram68_right : Option (Grid 12) := box30328_6_gram68_rightRows.map Grid.ofRows
private theorem box30328_6_gram68_right_eq : splitChild? row30328Orientation.signs box30328_6_gram68_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram68_right := by decide +kernel

private def box30328_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram68_left.bind (run row30328Orientation.signs 23 0x705353705320321053b731b7b3525320b210321031b753a7b1a571a5a175b073b3a2a37232707210a1b771a5ba75))).map Grid.toRows)
private def box30328_6_gram69_run0 : Option (Grid 12) := box30328_6_gram69_run0Rows.map Grid.ofRows
private theorem box30328_6_gram69_run0_eq : (box30328_6_gram68_left.bind (run row30328Orientation.signs 23 0x705353705320321053b731b7b3525320b210321031b753a7b1a571a5a175b073b3a2a37232707210a1b771a5ba75)) = box30328_6_gram69_run0 := by decide +kernel

private theorem box30328_6_gram69_run : box30328_6_gram68_left.bind (run row30328Orientation.signs 23 0x705353705320321053b731b7b3525320b210321031b753a7b1a571a5a175b073b3a2a37232707210a1b771a5ba75) = box30328_6_gram69_run0 :=
  box30328_6_gram69_run0_eq

def box30328_6_gram69 : Tree 12 := .close 23 0x705353705320321053b731b7b3525320b210321031b753a7b1a571a5a175b073b3a2a37232707210a1b771a5ba75
private theorem box30328_6_gram69_checked : box30328_6_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram69_run (by decide +kernel)

private def box30328_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram68_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a072725172a07150))).map Grid.toRows)
private def box30328_6_gram70_run0 : Option (Grid 12) := box30328_6_gram70_run0Rows.map Grid.ofRows
private theorem box30328_6_gram70_run0_eq : (box30328_6_gram68_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a072725172a07150)) = box30328_6_gram70_run0 := by decide +kernel

private theorem box30328_6_gram70_run : box30328_6_gram68_right.bind (run row30328Orientation.signs 7 0x50a770a5a075a072725172a07150) = box30328_6_gram70_run0 :=
  box30328_6_gram70_run0_eq

def box30328_6_gram70 : Tree 12 := .close 7 0x50a770a5a075a072725172a07150
private theorem box30328_6_gram70_checked : box30328_6_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram70_run (by decide +kernel)

def box30328_6_gram68 : Tree 12 := .split 10 0xa1b771a5a07272a0a1b7a07272a07120a07272a0 5 7 (-137124678549732) box30328_6_gram69 box30328_6_gram70
private theorem box30328_6_gram68_checked : box30328_6_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram68_run box30328_6_gram68_left_eq box30328_6_gram68_right_eq box30328_6_gram69_checked box30328_6_gram70_checked

private def box30328_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram67_right.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072607272a06370327086508230532053a7b3a56572a372a072607272a03270532053a7a07272a03270a07272a0a3706372a07272a0a0738073a072327072507230))).map Grid.toRows)
private def box30328_6_gram71_run0 : Option (Grid 12) := box30328_6_gram71_run0Rows.map Grid.ofRows
private theorem box30328_6_gram71_run0_eq : (box30328_6_gram67_right.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072607272a06370327086508230532053a7b3a56572a372a072607272a03270532053a7a07272a03270a07272a0a3706372a07272a0a0738073a072327072507230)) = box30328_6_gram71_run0 := by decide +kernel

private def box30328_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram71_run0.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072))).map Grid.toRows)
private def box30328_6_gram71_run32 : Option (Grid 12) := box30328_6_gram71_run32Rows.map Grid.ofRows
private theorem box30328_6_gram71_run32_eq : (box30328_6_gram71_run0.bind (run row30328Orientation.signs 32 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072)) = box30328_6_gram71_run32 := by decide +kernel

private def box30328_6_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram71_run32.bind (run row30328Orientation.signs 22 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b07360738053))).map Grid.toRows)
private def box30328_6_gram71_run64 : Option (Grid 12) := box30328_6_gram71_run64Rows.map Grid.ofRows
private theorem box30328_6_gram71_run64_eq : (box30328_6_gram71_run32.bind (run row30328Orientation.signs 22 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b07360738053)) = box30328_6_gram71_run64 := by decide +kernel

private theorem box30328_6_gram71_run : box30328_6_gram67_right.bind (run row30328Orientation.signs 86 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072607272a06370327086508230532053a7b3a56572a372a072607272a03270532053a7a07272a03270a07272a0a3706372a07272a0a0738073a072327072507230) = box30328_6_gram71_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072607272a06370327086508230532053a7b3a56572a372a072607272a03270532053a7a07272a03270a07272a0a3706372a07272a0a0738073a072327072507230 box30328_6_gram71_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072 box30328_6_gram71_run32_eq (box30328_6_gram71_run64_eq))

def box30328_6_gram71 : Tree 12 := .close 86 0x763063b8b387876565836073873286b063708650825087306520321063b882b680b6b3a531a5b073607380536072b05272a0865065205320a120b21063b853a7b3a5b073607380536572a372a0726072b05272a0327086505320b21063b853a7b3a5b07380536572a372a072607272a06370327086508230532053a7b3a56572a372a072607272a03270532053a7a07272a03270a07272a0a3706372a07272a0a0738073a072327072507230
private theorem box30328_6_gram71_checked : box30328_6_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram71_run (by decide +kernel)

def box30328_6_gram67 : Tree 12 := .split 2 0x31202150 0 7 (134486167441727) box30328_6_gram68 box30328_6_gram71
private theorem box30328_6_gram67_checked : box30328_6_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram67_run box30328_6_gram67_left_eq box30328_6_gram67_right_eq box30328_6_gram68_checked box30328_6_gram71_checked

def box30328_6_gram63 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (87423006527693) box30328_6_gram64 box30328_6_gram67
private theorem box30328_6_gram63_checked : box30328_6_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram63_run box30328_6_gram63_left_eq box30328_6_gram63_right_eq box30328_6_gram64_checked box30328_6_gram67_checked

def box30328_6_gram51 : Tree 12 := .split 2 0xb0838073 5 7 (-159776755304081) box30328_6_gram52 box30328_6_gram63
private theorem box30328_6_gram51_checked : box30328_6_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram51_run box30328_6_gram51_left_eq box30328_6_gram51_right_eq box30328_6_gram52_checked box30328_6_gram63_checked

private def box30328_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram50_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_6_gram72_run0 : Option (Grid 12) := box30328_6_gram72_run0Rows.map Grid.ofRows
private theorem box30328_6_gram72_run0_eq : (box30328_6_gram50_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230)) = box30328_6_gram72_run0 := by decide +kernel

private theorem box30328_6_gram72_run : box30328_6_gram50_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230) = box30328_6_gram72_run0 :=
  box30328_6_gram72_run0_eq

def box30328_6_gram72 : Tree 12 := .close 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230
private theorem box30328_6_gram72_checked : box30328_6_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram72_run (by decide +kernel)

def box30328_6_gram50 : Tree 12 := .split 0 0x0 0 7 (158017747898744) box30328_6_gram51 box30328_6_gram72
private theorem box30328_6_gram50_checked : box30328_6_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram50_run box30328_6_gram50_left_eq box30328_6_gram50_right_eq box30328_6_gram51_checked box30328_6_gram72_checked

def box30328_6_gram40 : Tree 12 := .split 1 0x72a5 0 5 (63891426070676) box30328_6_gram41 box30328_6_gram50
private theorem box30328_6_gram40_checked : box30328_6_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram40_run box30328_6_gram40_left_eq box30328_6_gram40_right_eq box30328_6_gram41_checked box30328_6_gram50_checked

private def box30328_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram39_right.bind (run row30328Orientation.signs 8 0x72a68073a6b765b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_6_gram73_run0 : Option (Grid 12) := box30328_6_gram73_run0Rows.map Grid.ofRows
private theorem box30328_6_gram73_run0_eq : (box30328_6_gram39_right.bind (run row30328Orientation.signs 8 0x72a68073a6b765b765a7b3a787b5ba75)) = box30328_6_gram73_run0 := by decide +kernel

private theorem box30328_6_gram73_run : box30328_6_gram39_right.bind (run row30328Orientation.signs 8 0x72a68073a6b765b765a7b3a787b5ba75) = box30328_6_gram73_run0 :=
  box30328_6_gram73_run0_eq

private def box30328_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram73_run0 0 0 0 5 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram73_left : Option (Grid 12) := box30328_6_gram73_leftRows.map Grid.ofRows
private theorem box30328_6_gram73_left_eq : splitChild? row30328Orientation.signs box30328_6_gram73_run0 0 0 0 5 (63891426070676) false = box30328_6_gram73_left := by decide +kernel

private def box30328_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram73_run0 0 0 0 5 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram73_right : Option (Grid 12) := box30328_6_gram73_rightRows.map Grid.ofRows
private theorem box30328_6_gram73_right_eq : splitChild? row30328Orientation.signs box30328_6_gram73_run0 0 0 0 5 (63891426070676) true = box30328_6_gram73_right := by decide +kernel

private def box30328_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram73_left.bind (run row30328Orientation.signs 11 0x87535320321053b73180815031208073502187502150))).map Grid.toRows)
private def box30328_6_gram74_run0 : Option (Grid 12) := box30328_6_gram74_run0Rows.map Grid.ofRows
private theorem box30328_6_gram74_run0_eq : (box30328_6_gram73_left.bind (run row30328Orientation.signs 11 0x87535320321053b73180815031208073502187502150)) = box30328_6_gram74_run0 := by decide +kernel

private theorem box30328_6_gram74_run : box30328_6_gram73_left.bind (run row30328Orientation.signs 11 0x87535320321053b73180815031208073502187502150) = box30328_6_gram74_run0 :=
  box30328_6_gram74_run0_eq

def box30328_6_gram74 : Tree 12 := .close 11 0x87535320321053b73180815031208073502187502150
private theorem box30328_6_gram74_checked : box30328_6_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram74_run (by decide +kernel)

private def box30328_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram73_right.bind (run row30328Orientation.signs 3 0x312060522150))).map Grid.toRows)
private def box30328_6_gram75_run0 : Option (Grid 12) := box30328_6_gram75_run0Rows.map Grid.ofRows
private theorem box30328_6_gram75_run0_eq : (box30328_6_gram73_right.bind (run row30328Orientation.signs 3 0x312060522150)) = box30328_6_gram75_run0 := by decide +kernel

private theorem box30328_6_gram75_run : box30328_6_gram73_right.bind (run row30328Orientation.signs 3 0x312060522150) = box30328_6_gram75_run0 :=
  box30328_6_gram75_run0_eq

private def box30328_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram75_run0 0 0 0 7 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram75_left : Option (Grid 12) := box30328_6_gram75_leftRows.map Grid.ofRows
private theorem box30328_6_gram75_left_eq : splitChild? row30328Orientation.signs box30328_6_gram75_run0 0 0 0 7 (158017747898744) false = box30328_6_gram75_left := by decide +kernel

private def box30328_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram75_run0 0 0 0 7 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram75_right : Option (Grid 12) := box30328_6_gram75_rightRows.map Grid.ofRows
private theorem box30328_6_gram75_right_eq : splitChild? row30328Orientation.signs box30328_6_gram75_run0 0 0 0 7 (158017747898744) true = box30328_6_gram75_right := by decide +kernel

private def box30328_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram75_left.bind (run row30328Orientation.signs 23 0x76536582637253808230652063205320321060b8b0a782b6a0858073b052318087508650b210a8b7b08380738750))).map Grid.toRows)
private def box30328_6_gram76_run0 : Option (Grid 12) := box30328_6_gram76_run0Rows.map Grid.ofRows
private theorem box30328_6_gram76_run0_eq : (box30328_6_gram75_left.bind (run row30328Orientation.signs 23 0x76536582637253808230652063205320321060b8b0a782b6a0858073b052318087508650b210a8b7b08380738750)) = box30328_6_gram76_run0 := by decide +kernel

private theorem box30328_6_gram76_run : box30328_6_gram75_left.bind (run row30328Orientation.signs 23 0x76536582637253808230652063205320321060b8b0a782b6a0858073b052318087508650b210a8b7b08380738750) = box30328_6_gram76_run0 :=
  box30328_6_gram76_run0_eq

def box30328_6_gram76 : Tree 12 := .close 23 0x76536582637253808230652063205320321060b8b0a782b6a0858073b052318087508650b210a8b7b08380738750
private theorem box30328_6_gram76_checked : box30328_6_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram76_run (by decide +kernel)

private def box30328_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram75_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230))).map Grid.toRows)
private def box30328_6_gram77_run0 : Option (Grid 12) := box30328_6_gram77_run0Rows.map Grid.ofRows
private theorem box30328_6_gram77_run0_eq : (box30328_6_gram75_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230)) = box30328_6_gram77_run0 := by decide +kernel

private theorem box30328_6_gram77_run : box30328_6_gram75_right.bind (run row30328Orientation.signs 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230) = box30328_6_gram77_run0 :=
  box30328_6_gram77_run0_eq

def box30328_6_gram77 : Tree 12 := .close 16 0x723032a772a6a273a672a37232707230a32032a7a073a372327072a6a6727230
private theorem box30328_6_gram77_checked : box30328_6_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram77_run (by decide +kernel)

def box30328_6_gram75 : Tree 12 := .split 3 0x312060522150 0 7 (158017747898744) box30328_6_gram76 box30328_6_gram77
private theorem box30328_6_gram75_checked : box30328_6_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram75_run box30328_6_gram75_left_eq box30328_6_gram75_right_eq box30328_6_gram76_checked box30328_6_gram77_checked

def box30328_6_gram73 : Tree 12 := .split 8 0x72a68073a6b765b765a7b3a787b5ba75 0 5 (63891426070676) box30328_6_gram74 box30328_6_gram75
private theorem box30328_6_gram73_checked : box30328_6_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram73_run box30328_6_gram73_left_eq box30328_6_gram73_right_eq box30328_6_gram74_checked box30328_6_gram75_checked

def box30328_6_gram39 : Tree 12 := .split 2 0xa0737230 5 7 (-114472601795383) box30328_6_gram40 box30328_6_gram73
theorem box30328_6_gram39_checked : box30328_6_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram39_run box30328_6_gram39_left_eq box30328_6_gram39_right_eq box30328_6_gram40_checked box30328_6_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
