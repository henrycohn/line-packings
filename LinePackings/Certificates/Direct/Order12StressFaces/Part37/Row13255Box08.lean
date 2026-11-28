module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13255 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13255_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13255Pattern row13255Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13255_8_start : Option (Grid 12) := box13255_8_startRows.map Grid.ofRows
private theorem box13255_8_start_eq : (some (angleStart row13255Pattern row13255Cuts (207112806300908, 207482242207841))) = box13255_8_start := by decide +kernel

private def box13255_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_start.bind (run row13255Orientation.signs 12 0x6371612072a6a276213032102130321084a961a772a661a4))).map Grid.toRows)
private def box13255_8_gram0_run0 : Option (Grid 12) := box13255_8_gram0_run0Rows.map Grid.ofRows
private theorem box13255_8_gram0_run0_eq : (box13255_8_start.bind (run row13255Orientation.signs 12 0x6371612072a6a276213032102130321084a961a772a661a4)) = box13255_8_gram0_run0 := by decide +kernel

private theorem box13255_8_gram0_run : box13255_8_start.bind (run row13255Orientation.signs 12 0x6371612072a6a276213032102130321084a961a772a661a4) = box13255_8_gram0_run0 :=
  box13255_8_gram0_run0_eq

private def box13255_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram0_run0 0 0 3 4 (105052281440438) false).map Grid.toRows)
private def box13255_8_gram0_left : Option (Grid 12) := box13255_8_gram0_leftRows.map Grid.ofRows
private theorem box13255_8_gram0_left_eq : splitChild? row13255Orientation.signs box13255_8_gram0_run0 0 0 3 4 (105052281440438) false = box13255_8_gram0_left := by decide +kernel

private def box13255_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram0_run0 0 0 3 4 (105052281440438) true).map Grid.toRows)
private def box13255_8_gram0_right : Option (Grid 12) := box13255_8_gram0_rightRows.map Grid.ofRows
private theorem box13255_8_gram0_right_eq : splitChild? row13255Orientation.signs box13255_8_gram0_run0 0 0 3 4 (105052281440438) true = box13255_8_gram0_right := by decide +kernel

private theorem box13255_8_gram1_run : box13255_8_gram0_left.bind (run row13255Orientation.signs 0 0x0) = box13255_8_gram0_left :=
  run_from_zero row13255Orientation.signs 0 box13255_8_gram0_left

private def box13255_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram0_left 0 0 4 7 (-127510025313596) false).map Grid.toRows)
private def box13255_8_gram1_left : Option (Grid 12) := box13255_8_gram1_leftRows.map Grid.ofRows
private theorem box13255_8_gram1_left_eq : splitChild? row13255Orientation.signs box13255_8_gram0_left 0 0 4 7 (-127510025313596) false = box13255_8_gram1_left := by decide +kernel

private def box13255_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram0_left 0 0 4 7 (-127510025313596) true).map Grid.toRows)
private def box13255_8_gram1_right : Option (Grid 12) := box13255_8_gram1_rightRows.map Grid.ofRows
private theorem box13255_8_gram1_right_eq : splitChild? row13255Orientation.signs box13255_8_gram0_left 0 0 4 7 (-127510025313596) true = box13255_8_gram1_right := by decide +kernel

private theorem box13255_8_gram2_run : box13255_8_gram1_left.bind (run row13255Orientation.signs 0 0x0) = box13255_8_gram1_left :=
  run_from_zero row13255Orientation.signs 0 box13255_8_gram1_left

private def box13255_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram1_left 0 0 3 4 (64184844151176) false).map Grid.toRows)
private def box13255_8_gram2_left : Option (Grid 12) := box13255_8_gram2_leftRows.map Grid.ofRows
private theorem box13255_8_gram2_left_eq : splitChild? row13255Orientation.signs box13255_8_gram1_left 0 0 3 4 (64184844151176) false = box13255_8_gram2_left := by decide +kernel

private def box13255_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram1_left 0 0 3 4 (64184844151176) true).map Grid.toRows)
private def box13255_8_gram2_right : Option (Grid 12) := box13255_8_gram2_rightRows.map Grid.ofRows
private theorem box13255_8_gram2_right_eq : splitChild? row13255Orientation.signs box13255_8_gram1_left 0 0 3 4 (64184844151176) true = box13255_8_gram2_right := by decide +kernel

private def box13255_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram2_left.bind (run row13255Orientation.signs 1 0x93a4))).map Grid.toRows)
private def box13255_8_gram3_run0 : Option (Grid 12) := box13255_8_gram3_run0Rows.map Grid.ofRows
private theorem box13255_8_gram3_run0_eq : (box13255_8_gram2_left.bind (run row13255Orientation.signs 1 0x93a4)) = box13255_8_gram3_run0 := by decide +kernel

private theorem box13255_8_gram3_run : box13255_8_gram2_left.bind (run row13255Orientation.signs 1 0x93a4) = box13255_8_gram3_run0 :=
  box13255_8_gram3_run0_eq

private def box13255_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram3_run0 0 0 4 7 (-167496133760719) false).map Grid.toRows)
private def box13255_8_gram3_left : Option (Grid 12) := box13255_8_gram3_leftRows.map Grid.ofRows
private theorem box13255_8_gram3_left_eq : splitChild? row13255Orientation.signs box13255_8_gram3_run0 0 0 4 7 (-167496133760719) false = box13255_8_gram3_left := by decide +kernel

private def box13255_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram3_run0 0 0 4 7 (-167496133760719) true).map Grid.toRows)
private def box13255_8_gram3_right : Option (Grid 12) := box13255_8_gram3_rightRows.map Grid.ofRows
private theorem box13255_8_gram3_right_eq : splitChild? row13255Orientation.signs box13255_8_gram3_run0 0 0 4 7 (-167496133760719) true = box13255_8_gram3_right := by decide +kernel

private def box13255_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram3_left.bind (run row13255Orientation.signs 15 0x612021a772a6a2766094a27172619031403196ba61a771a4a194ba749174))).map Grid.toRows)
private def box13255_8_gram4_run0 : Option (Grid 12) := box13255_8_gram4_run0Rows.map Grid.ofRows
private theorem box13255_8_gram4_run0_eq : (box13255_8_gram3_left.bind (run row13255Orientation.signs 15 0x612021a772a6a2766094a27172619031403196ba61a771a4a194ba749174)) = box13255_8_gram4_run0 := by decide +kernel

private theorem box13255_8_gram4_run : box13255_8_gram3_left.bind (run row13255Orientation.signs 15 0x612021a772a6a2766094a27172619031403196ba61a771a4a194ba749174) = box13255_8_gram4_run0 :=
  box13255_8_gram4_run0_eq

def box13255_8_gram4 : Tree 12 := .close 15 0x612021a772a6a2766094a27172619031403196ba61a771a4a194ba749174
private theorem box13255_8_gram4_checked : box13255_8_gram4.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13255_8_gram4_run (by decide +kernel)

private def box13255_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram3_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674))).map Grid.toRows)
private def box13255_8_gram5_run0 : Option (Grid 12) := box13255_8_gram5_run0Rows.map Grid.ofRows
private theorem box13255_8_gram5_run0_eq : (box13255_8_gram3_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674)) = box13255_8_gram5_run0 := by decide +kernel

private theorem box13255_8_gram5_run : box13255_8_gram3_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674) = box13255_8_gram5_run0 :=
  box13255_8_gram5_run0_eq

private def box13255_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram5_run0 0 0 3 4 (43751125506545) false).map Grid.toRows)
private def box13255_8_gram5_left : Option (Grid 12) := box13255_8_gram5_leftRows.map Grid.ofRows
private theorem box13255_8_gram5_left_eq : splitChild? row13255Orientation.signs box13255_8_gram5_run0 0 0 3 4 (43751125506545) false = box13255_8_gram5_left := by decide +kernel

private def box13255_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram5_run0 0 0 3 4 (43751125506545) true).map Grid.toRows)
private def box13255_8_gram5_right : Option (Grid 12) := box13255_8_gram5_rightRows.map Grid.ofRows
private theorem box13255_8_gram5_right_eq : splitChild? row13255Orientation.signs box13255_8_gram5_run0 0 0 3 4 (43751125506545) true = box13255_8_gram5_right := by decide +kernel

private def box13255_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram5_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031))).map Grid.toRows)
private def box13255_8_gram6_run0 : Option (Grid 12) := box13255_8_gram6_run0Rows.map Grid.ofRows
private theorem box13255_8_gram6_run0_eq : (box13255_8_gram5_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031)) = box13255_8_gram6_run0 := by decide +kernel

private theorem box13255_8_gram6_run : box13255_8_gram5_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031) = box13255_8_gram6_run0 :=
  box13255_8_gram6_run0_eq

def box13255_8_gram6 : Tree 12 := .close 11 0x631060a770a6a07670a3604360a1a031a143a0414031
private theorem box13255_8_gram6_checked : box13255_8_gram6.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box13255_8_gram6_run (by decide +kernel)

private def box13255_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram5_right.bind (run row13255Orientation.signs 10 0xa07660436340609470a3a0439043a04190414031))).map Grid.toRows)
private def box13255_8_gram7_run0 : Option (Grid 12) := box13255_8_gram7_run0Rows.map Grid.ofRows
private theorem box13255_8_gram7_run0_eq : (box13255_8_gram5_right.bind (run row13255Orientation.signs 10 0xa07660436340609470a3a0439043a04190414031)) = box13255_8_gram7_run0 := by decide +kernel

private theorem box13255_8_gram7_run : box13255_8_gram5_right.bind (run row13255Orientation.signs 10 0xa07660436340609470a3a0439043a04190414031) = box13255_8_gram7_run0 :=
  box13255_8_gram7_run0_eq

def box13255_8_gram7 : Tree 12 := .close 10 0xa07660436340609470a3a0439043a04190414031
private theorem box13255_8_gram7_checked : box13255_8_gram7.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram7_run (by decide +kernel)

def box13255_8_gram5 : Tree 12 := .split 4 0x96ba64a7ba749674 3 4 (43751125506545) box13255_8_gram6 box13255_8_gram7
private theorem box13255_8_gram5_checked : box13255_8_gram5.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13255_8_gram5_run box13255_8_gram5_left_eq box13255_8_gram5_right_eq box13255_8_gram6_checked box13255_8_gram7_checked

def box13255_8_gram3 : Tree 12 := .split 1 0x93a4 4 7 (-167496133760719) box13255_8_gram4 box13255_8_gram5
private theorem box13255_8_gram3_checked : box13255_8_gram3.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13255_8_gram3_run box13255_8_gram3_left_eq box13255_8_gram3_right_eq box13255_8_gram4_checked box13255_8_gram5_checked

private def box13255_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram2_right.bind (run row13255Orientation.signs 9 0x60a770a6a0316031634060737043a0414031))).map Grid.toRows)
private def box13255_8_gram8_run0 : Option (Grid 12) := box13255_8_gram8_run0Rows.map Grid.ofRows
private theorem box13255_8_gram8_run0_eq : (box13255_8_gram2_right.bind (run row13255Orientation.signs 9 0x60a770a6a0316031634060737043a0414031)) = box13255_8_gram8_run0 := by decide +kernel

private theorem box13255_8_gram8_run : box13255_8_gram2_right.bind (run row13255Orientation.signs 9 0x60a770a6a0316031634060737043a0414031) = box13255_8_gram8_run0 :=
  box13255_8_gram8_run0_eq

def box13255_8_gram8 : Tree 12 := .close 9 0x60a770a6a0316031634060737043a0414031
private theorem box13255_8_gram8_checked : box13255_8_gram8.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram8_run (by decide +kernel)

def box13255_8_gram2 : Tree 12 := .split 0 0x0 3 4 (64184844151176) box13255_8_gram3 box13255_8_gram8
private theorem box13255_8_gram2_checked : box13255_8_gram2.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13255_8_gram2_run box13255_8_gram2_left_eq box13255_8_gram2_right_eq box13255_8_gram3_checked box13255_8_gram8_checked

private theorem box13255_8_gram9_run : box13255_8_gram1_right.bind (run row13255Orientation.signs 0 0x0) = box13255_8_gram1_right :=
  run_from_zero row13255Orientation.signs 0 box13255_8_gram1_right

private def box13255_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram1_right 0 0 3 4 (64184844151176) false).map Grid.toRows)
private def box13255_8_gram9_left : Option (Grid 12) := box13255_8_gram9_leftRows.map Grid.ofRows
private theorem box13255_8_gram9_left_eq : splitChild? row13255Orientation.signs box13255_8_gram1_right 0 0 3 4 (64184844151176) false = box13255_8_gram9_left := by decide +kernel

private def box13255_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram1_right 0 0 3 4 (64184844151176) true).map Grid.toRows)
private def box13255_8_gram9_right : Option (Grid 12) := box13255_8_gram9_rightRows.map Grid.ofRows
private theorem box13255_8_gram9_right_eq : splitChild? row13255Orientation.signs box13255_8_gram1_right 0 0 3 4 (64184844151176) true = box13255_8_gram9_right := by decide +kernel

private def box13255_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram9_left.bind (run row13255Orientation.signs 2 0x914393a4))).map Grid.toRows)
private def box13255_8_gram10_run0 : Option (Grid 12) := box13255_8_gram10_run0Rows.map Grid.ofRows
private theorem box13255_8_gram10_run0_eq : (box13255_8_gram9_left.bind (run row13255Orientation.signs 2 0x914393a4)) = box13255_8_gram10_run0 := by decide +kernel

private theorem box13255_8_gram10_run : box13255_8_gram9_left.bind (run row13255Orientation.signs 2 0x914393a4) = box13255_8_gram10_run0 :=
  box13255_8_gram10_run0_eq

private def box13255_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram10_run0 0 0 4 7 (-87523916866473) false).map Grid.toRows)
private def box13255_8_gram10_left : Option (Grid 12) := box13255_8_gram10_leftRows.map Grid.ofRows
private theorem box13255_8_gram10_left_eq : splitChild? row13255Orientation.signs box13255_8_gram10_run0 0 0 4 7 (-87523916866473) false = box13255_8_gram10_left := by decide +kernel

private def box13255_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram10_run0 0 0 4 7 (-87523916866473) true).map Grid.toRows)
private def box13255_8_gram10_right : Option (Grid 12) := box13255_8_gram10_rightRows.map Grid.ofRows
private theorem box13255_8_gram10_right_eq : splitChild? row13255Orientation.signs box13255_8_gram10_run0 0 0 4 7 (-87523916866473) true = box13255_8_gram10_right := by decide +kernel

private def box13255_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram10_left.bind (run row13255Orientation.signs 3 0x86a964a79674))).map Grid.toRows)
private def box13255_8_gram11_run0 : Option (Grid 12) := box13255_8_gram11_run0Rows.map Grid.ofRows
private theorem box13255_8_gram11_run0_eq : (box13255_8_gram10_left.bind (run row13255Orientation.signs 3 0x86a964a79674)) = box13255_8_gram11_run0 := by decide +kernel

private theorem box13255_8_gram11_run : box13255_8_gram10_left.bind (run row13255Orientation.signs 3 0x86a964a79674) = box13255_8_gram11_run0 :=
  box13255_8_gram11_run0_eq

private def box13255_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram11_run0 0 0 3 4 (43751125506545) false).map Grid.toRows)
private def box13255_8_gram11_left : Option (Grid 12) := box13255_8_gram11_leftRows.map Grid.ofRows
private theorem box13255_8_gram11_left_eq : splitChild? row13255Orientation.signs box13255_8_gram11_run0 0 0 3 4 (43751125506545) false = box13255_8_gram11_left := by decide +kernel

private def box13255_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_8_gram11_run0 0 0 3 4 (43751125506545) true).map Grid.toRows)
private def box13255_8_gram11_right : Option (Grid 12) := box13255_8_gram11_rightRows.map Grid.ofRows
private theorem box13255_8_gram11_right_eq : splitChild? row13255Orientation.signs box13255_8_gram11_run0 0 0 3 4 (43751125506545) true = box13255_8_gram11_right := by decide +kernel

private def box13255_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram11_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031))).map Grid.toRows)
private def box13255_8_gram12_run0 : Option (Grid 12) := box13255_8_gram12_run0Rows.map Grid.ofRows
private theorem box13255_8_gram12_run0_eq : (box13255_8_gram11_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031)) = box13255_8_gram12_run0 := by decide +kernel

private theorem box13255_8_gram12_run : box13255_8_gram11_left.bind (run row13255Orientation.signs 11 0x631060a770a6a07670a3604360a1a031a143a0414031) = box13255_8_gram12_run0 :=
  box13255_8_gram12_run0_eq

def box13255_8_gram12 : Tree 12 := .close 11 0x631060a770a6a07670a3604360a1a031a143a0414031
private theorem box13255_8_gram12_checked : box13255_8_gram12.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box13255_8_gram12_run (by decide +kernel)

private def box13255_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram11_right.bind (run row13255Orientation.signs 10 0xa076604360a16340608470a38643a043a0414031))).map Grid.toRows)
private def box13255_8_gram13_run0 : Option (Grid 12) := box13255_8_gram13_run0Rows.map Grid.ofRows
private theorem box13255_8_gram13_run0_eq : (box13255_8_gram11_right.bind (run row13255Orientation.signs 10 0xa076604360a16340608470a38643a043a0414031)) = box13255_8_gram13_run0 := by decide +kernel

private theorem box13255_8_gram13_run : box13255_8_gram11_right.bind (run row13255Orientation.signs 10 0xa076604360a16340608470a38643a043a0414031) = box13255_8_gram13_run0 :=
  box13255_8_gram13_run0_eq

def box13255_8_gram13 : Tree 12 := .close 10 0xa076604360a16340608470a38643a043a0414031
private theorem box13255_8_gram13_checked : box13255_8_gram13.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram13_run (by decide +kernel)

def box13255_8_gram11 : Tree 12 := .split 3 0x86a964a79674 3 4 (43751125506545) box13255_8_gram12 box13255_8_gram13
private theorem box13255_8_gram11_checked : box13255_8_gram11.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box13255_8_gram11_run box13255_8_gram11_left_eq box13255_8_gram11_right_eq box13255_8_gram12_checked box13255_8_gram13_checked

private def box13255_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram10_right.bind (run row13255Orientation.signs 3 0x319491749741))).map Grid.toRows)
private def box13255_8_gram14_run0 : Option (Grid 12) := box13255_8_gram14_run0Rows.map Grid.ofRows
private theorem box13255_8_gram14_run0_eq : (box13255_8_gram10_right.bind (run row13255Orientation.signs 3 0x319491749741)) = box13255_8_gram14_run0 := by decide +kernel

private theorem box13255_8_gram14_run : box13255_8_gram10_right.bind (run row13255Orientation.signs 3 0x319491749741) = box13255_8_gram14_run0 :=
  box13255_8_gram14_run0_eq

def box13255_8_gram14 : Tree 12 := .close 3 0x319491749741
private theorem box13255_8_gram14_checked : box13255_8_gram14.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram14_run (by decide +kernel)

def box13255_8_gram10 : Tree 12 := .split 2 0x914393a4 4 7 (-87523916866473) box13255_8_gram11 box13255_8_gram14
private theorem box13255_8_gram10_checked : box13255_8_gram10.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box13255_8_gram10_run box13255_8_gram10_left_eq box13255_8_gram10_right_eq box13255_8_gram11_checked box13255_8_gram14_checked

private def box13255_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram9_right.bind (run row13255Orientation.signs 12 0x631060a770a6a07670646073634070a360a1a031a0414031))).map Grid.toRows)
private def box13255_8_gram15_run0 : Option (Grid 12) := box13255_8_gram15_run0Rows.map Grid.ofRows
private theorem box13255_8_gram15_run0_eq : (box13255_8_gram9_right.bind (run row13255Orientation.signs 12 0x631060a770a6a07670646073634070a360a1a031a0414031)) = box13255_8_gram15_run0 := by decide +kernel

private theorem box13255_8_gram15_run : box13255_8_gram9_right.bind (run row13255Orientation.signs 12 0x631060a770a6a07670646073634070a360a1a031a0414031) = box13255_8_gram15_run0 :=
  box13255_8_gram15_run0_eq

def box13255_8_gram15 : Tree 12 := .close 12 0x631060a770a6a07670646073634070a360a1a031a0414031
private theorem box13255_8_gram15_checked : box13255_8_gram15.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram15_run (by decide +kernel)

def box13255_8_gram9 : Tree 12 := .split 0 0x0 3 4 (64184844151176) box13255_8_gram10 box13255_8_gram15
private theorem box13255_8_gram9_checked : box13255_8_gram9.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13255_8_gram9_run box13255_8_gram9_left_eq box13255_8_gram9_right_eq box13255_8_gram10_checked box13255_8_gram15_checked

def box13255_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-127510025313596) box13255_8_gram2 box13255_8_gram9
private theorem box13255_8_gram1_checked : box13255_8_gram1.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13255_8_gram1_run box13255_8_gram1_left_eq box13255_8_gram1_right_eq box13255_8_gram2_checked box13255_8_gram9_checked

private def box13255_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_8_gram0_right.bind (run row13255Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13255_8_gram16_run0 : Option (Grid 12) := box13255_8_gram16_run0Rows.map Grid.ofRows
private theorem box13255_8_gram16_run0_eq : (box13255_8_gram0_right.bind (run row13255Orientation.signs 1 0x3041)) = box13255_8_gram16_run0 := by decide +kernel

private theorem box13255_8_gram16_run : box13255_8_gram0_right.bind (run row13255Orientation.signs 1 0x3041) = box13255_8_gram16_run0 :=
  box13255_8_gram16_run0_eq

def box13255_8_gram16 : Tree 12 := .close 1 0x3041
private theorem box13255_8_gram16_checked : box13255_8_gram16.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box13255_8_gram16_run (by decide +kernel)

def box13255_8_gram0 : Tree 12 := .split 12 0x6371612072a6a276213032102130321084a961a772a661a4 3 4 (105052281440438) box13255_8_gram1 box13255_8_gram16
private theorem box13255_8_gram0_checked : box13255_8_gram0.checkToFrom row13255Orientation.signs (fun _ => false) box13255_8_start = true :=
  Tree.checkToFrom_split_eq box13255_8_gram0_run box13255_8_gram0_left_eq box13255_8_gram0_right_eq box13255_8_gram1_checked box13255_8_gram16_checked

def box13255_8 : CoherenceTree 12 := .box box13255_8_gram0

theorem box13255_8_checked : box13255_8.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13255Pattern) (s := row13255Orientation.signs) (cuts := row13255Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13255_8_gram0)
    box13255_8_start_eq box13255_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
