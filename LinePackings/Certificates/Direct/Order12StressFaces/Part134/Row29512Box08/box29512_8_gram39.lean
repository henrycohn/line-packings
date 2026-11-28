module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_8_gram39_run : box29512_8_gram38_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram38_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram38_left

private def box29512_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram38_left 0 0 0 8 (161973164625161) false).map Grid.toRows)
private def box29512_8_gram39_left : Option (Grid 12) := box29512_8_gram39_leftRows.map Grid.ofRows
private theorem box29512_8_gram39_left_eq : splitChild? row29512Orientation.signs box29512_8_gram38_left 0 0 0 8 (161973164625161) false = box29512_8_gram39_left := by decide +kernel

private def box29512_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram38_left 0 0 0 8 (161973164625161) true).map Grid.toRows)
private def box29512_8_gram39_right : Option (Grid 12) := box29512_8_gram39_rightRows.map Grid.ofRows
private theorem box29512_8_gram39_right_eq : splitChild? row29512Orientation.signs box29512_8_gram38_left 0 0 0 8 (161973164625161) true = box29512_8_gram39_right := by decide +kernel

private theorem box29512_8_gram40_run : box29512_8_gram39_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram39_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram39_left

private def box29512_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram39_left 0 0 4 8 (-91561698861648) false).map Grid.toRows)
private def box29512_8_gram40_left : Option (Grid 12) := box29512_8_gram40_leftRows.map Grid.ofRows
private theorem box29512_8_gram40_left_eq : splitChild? row29512Orientation.signs box29512_8_gram39_left 0 0 4 8 (-91561698861648) false = box29512_8_gram40_left := by decide +kernel

private def box29512_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram39_left 0 0 4 8 (-91561698861648) true).map Grid.toRows)
private def box29512_8_gram40_right : Option (Grid 12) := box29512_8_gram40_rightRows.map Grid.ofRows
private theorem box29512_8_gram40_right_eq : splitChild? row29512Orientation.signs box29512_8_gram39_left 0 0 4 8 (-91561698861648) true = box29512_8_gram40_right := by decide +kernel

private theorem box29512_8_gram41_run : box29512_8_gram40_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram40_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram40_left

private def box29512_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram40_left 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box29512_8_gram41_left : Option (Grid 12) := box29512_8_gram41_leftRows.map Grid.ofRows
private theorem box29512_8_gram41_left_eq : splitChild? row29512Orientation.signs box29512_8_gram40_left 0 0 0 8 (139403343787288) false = box29512_8_gram41_left := by decide +kernel

private def box29512_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram40_left 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box29512_8_gram41_right : Option (Grid 12) := box29512_8_gram41_rightRows.map Grid.ofRows
private theorem box29512_8_gram41_right_eq : splitChild? row29512Orientation.signs box29512_8_gram40_left 0 0 0 8 (139403343787288) true = box29512_8_gram41_right := by decide +kernel

private def box29512_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram41_left.bind (run row29512Orientation.signs 4 0xa098a08490838340))).map Grid.toRows)
private def box29512_8_gram42_run0 : Option (Grid 12) := box29512_8_gram42_run0Rows.map Grid.ofRows
private theorem box29512_8_gram42_run0_eq : (box29512_8_gram41_left.bind (run row29512Orientation.signs 4 0xa098a08490838340)) = box29512_8_gram42_run0 := by decide +kernel

private theorem box29512_8_gram42_run : box29512_8_gram41_left.bind (run row29512Orientation.signs 4 0xa098a08490838340) = box29512_8_gram42_run0 :=
  box29512_8_gram42_run0_eq

def box29512_8_gram42 : Tree 12 := .close 4 0xa098a08490838340
private theorem box29512_8_gram42_checked : box29512_8_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram42_run (by decide +kernel)

private def box29512_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram41_right.bind (run row29512Orientation.signs 32 0xa06560a4a684a084506450a36472607254a176816481a651645184a04280a340a1406187608761a581a480a4a1847184a084a04184a0a187a087a685a7847082874087318721834081408130))).map Grid.toRows)
private def box29512_8_gram43_run0 : Option (Grid 12) := box29512_8_gram43_run0Rows.map Grid.ofRows
private theorem box29512_8_gram43_run0_eq : (box29512_8_gram41_right.bind (run row29512Orientation.signs 32 0xa06560a4a684a084506450a36472607254a176816481a651645184a04280a340a1406187608761a581a480a4a1847184a084a04184a0a187a087a685a7847082874087318721834081408130)) = box29512_8_gram43_run0 := by decide +kernel

private def box29512_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram43_run0.bind (run row29512Orientation.signs 6 0xa06560a4a684a084506450a3))).map Grid.toRows)
private def box29512_8_gram43_run32 : Option (Grid 12) := box29512_8_gram43_run32Rows.map Grid.ofRows
private theorem box29512_8_gram43_run32_eq : (box29512_8_gram43_run0.bind (run row29512Orientation.signs 6 0xa06560a4a684a084506450a3)) = box29512_8_gram43_run32 := by decide +kernel

private theorem box29512_8_gram43_run : box29512_8_gram41_right.bind (run row29512Orientation.signs 38 0xa06560a4a684a084506450a36472607254a176816481a651645184a04280a340a1406187608761a581a480a4a1847184a084a04184a0a187a087a685a7847082874087318721834081408130) = box29512_8_gram43_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0xa06560a4a684a084506450a36472607254a176816481a651645184a04280a340a1406187608761a581a480a4a1847184a084a04184a0a187a087a685a7847082874087318721834081408130 box29512_8_gram43_run0_eq (box29512_8_gram43_run32_eq)

def box29512_8_gram43 : Tree 12 := .close 38 0xa06560a4a684a084506450a36472607254a176816481a651645184a04280a340a1406187608761a581a480a4a1847184a084a04184a0a187a087a685a7847082874087318721834081408130
private theorem box29512_8_gram43_checked : box29512_8_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram43_run (by decide +kernel)

def box29512_8_gram41 : Tree 12 := .split 0 0x0 0 8 (139403343787288) box29512_8_gram42 box29512_8_gram43
private theorem box29512_8_gram41_checked : box29512_8_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram41_run box29512_8_gram41_left_eq box29512_8_gram41_right_eq box29512_8_gram42_checked box29512_8_gram43_checked

private theorem box29512_8_gram44_run : box29512_8_gram40_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram40_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram40_right

private def box29512_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram40_right 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box29512_8_gram44_left : Option (Grid 12) := box29512_8_gram44_leftRows.map Grid.ofRows
private theorem box29512_8_gram44_left_eq : splitChild? row29512Orientation.signs box29512_8_gram40_right 0 0 0 8 (139403343787288) false = box29512_8_gram44_left := by decide +kernel

private def box29512_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram40_right 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box29512_8_gram44_right : Option (Grid 12) := box29512_8_gram44_rightRows.map Grid.ofRows
private theorem box29512_8_gram44_right_eq : splitChild? row29512Orientation.signs box29512_8_gram40_right 0 0 0 8 (139403343787288) true = box29512_8_gram44_right := by decide +kernel

private def box29512_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram44_left.bind (run row29512Orientation.signs 5 0x87408720708487424280))).map Grid.toRows)
private def box29512_8_gram45_run0 : Option (Grid 12) := box29512_8_gram45_run0Rows.map Grid.ofRows
private theorem box29512_8_gram45_run0_eq : (box29512_8_gram44_left.bind (run row29512Orientation.signs 5 0x87408720708487424280)) = box29512_8_gram45_run0 := by decide +kernel

private theorem box29512_8_gram45_run : box29512_8_gram44_left.bind (run row29512Orientation.signs 5 0x87408720708487424280) = box29512_8_gram45_run0 :=
  box29512_8_gram45_run0_eq

def box29512_8_gram45 : Tree 12 := .close 5 0x87408720708487424280
private theorem box29512_8_gram45_checked : box29512_8_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram45_run (by decide +kernel)

private def box29512_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram44_right.bind (run row29512Orientation.signs 17 0xa165a140a1876187a7847184a0847682a0828740a284873187214280834081408130))).map Grid.toRows)
private def box29512_8_gram46_run0 : Option (Grid 12) := box29512_8_gram46_run0Rows.map Grid.ofRows
private theorem box29512_8_gram46_run0_eq : (box29512_8_gram44_right.bind (run row29512Orientation.signs 17 0xa165a140a1876187a7847184a0847682a0828740a284873187214280834081408130)) = box29512_8_gram46_run0 := by decide +kernel

private theorem box29512_8_gram46_run : box29512_8_gram44_right.bind (run row29512Orientation.signs 17 0xa165a140a1876187a7847184a0847682a0828740a284873187214280834081408130) = box29512_8_gram46_run0 :=
  box29512_8_gram46_run0_eq

def box29512_8_gram46 : Tree 12 := .close 17 0xa165a140a1876187a7847184a0847682a0828740a284873187214280834081408130
private theorem box29512_8_gram46_checked : box29512_8_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram46_run (by decide +kernel)

def box29512_8_gram44 : Tree 12 := .split 0 0x0 0 8 (139403343787288) box29512_8_gram45 box29512_8_gram46
private theorem box29512_8_gram44_checked : box29512_8_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram44_run box29512_8_gram44_left_eq box29512_8_gram44_right_eq box29512_8_gram45_checked box29512_8_gram46_checked

def box29512_8_gram40 : Tree 12 := .split 0 0x0 4 8 (-91561698861648) box29512_8_gram41 box29512_8_gram44
private theorem box29512_8_gram40_checked : box29512_8_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram40_run box29512_8_gram40_left_eq box29512_8_gram40_right_eq box29512_8_gram41_checked box29512_8_gram44_checked

private theorem box29512_8_gram47_run : box29512_8_gram39_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram39_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram39_right

private def box29512_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram39_right 0 0 4 8 (-91561698861648) false).map Grid.toRows)
private def box29512_8_gram47_left : Option (Grid 12) := box29512_8_gram47_leftRows.map Grid.ofRows
private theorem box29512_8_gram47_left_eq : splitChild? row29512Orientation.signs box29512_8_gram39_right 0 0 4 8 (-91561698861648) false = box29512_8_gram47_left := by decide +kernel

private def box29512_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram39_right 0 0 4 8 (-91561698861648) true).map Grid.toRows)
private def box29512_8_gram47_right : Option (Grid 12) := box29512_8_gram47_rightRows.map Grid.ofRows
private theorem box29512_8_gram47_right_eq : splitChild? row29512Orientation.signs box29512_8_gram39_right 0 0 4 8 (-91561698861648) true = box29512_8_gram47_right := by decide +kernel

private def box29512_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram47_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_8_gram48_run0 : Option (Grid 12) := box29512_8_gram48_run0Rows.map Grid.ofRows
private theorem box29512_8_gram48_run0_eq : (box29512_8_gram47_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_8_gram48_run0 := by decide +kernel

private theorem box29512_8_gram48_run : box29512_8_gram47_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_8_gram48_run0 :=
  box29512_8_gram48_run0_eq

private def box29512_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram48_run0 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram48_left : Option (Grid 12) := box29512_8_gram48_leftRows.map Grid.ofRows
private theorem box29512_8_gram48_left_eq : splitChild? row29512Orientation.signs box29512_8_gram48_run0 0 0 0 8 (184542985463034) false = box29512_8_gram48_left := by decide +kernel

private def box29512_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram48_run0 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram48_right : Option (Grid 12) := box29512_8_gram48_rightRows.map Grid.ofRows
private theorem box29512_8_gram48_right_eq : splitChild? row29512Orientation.signs box29512_8_gram48_run0 0 0 0 8 (184542985463034) true = box29512_8_gram48_right := by decide +kernel

private def box29512_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram48_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_8_gram49_run0 : Option (Grid 12) := box29512_8_gram49_run0Rows.map Grid.ofRows
private theorem box29512_8_gram49_run0_eq : (box29512_8_gram48_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_8_gram49_run0 := by decide +kernel

private theorem box29512_8_gram49_run : box29512_8_gram48_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_8_gram49_run0 :=
  box29512_8_gram49_run0_eq

private def box29512_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram49_run0 0 0 4 8 (-103116809605574) false).map Grid.toRows)
private def box29512_8_gram49_left : Option (Grid 12) := box29512_8_gram49_leftRows.map Grid.ofRows
private theorem box29512_8_gram49_left_eq : splitChild? row29512Orientation.signs box29512_8_gram49_run0 0 0 4 8 (-103116809605574) false = box29512_8_gram49_left := by decide +kernel

private def box29512_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram49_run0 0 0 4 8 (-103116809605574) true).map Grid.toRows)
private def box29512_8_gram49_right : Option (Grid 12) := box29512_8_gram49_rightRows.map Grid.ofRows
private theorem box29512_8_gram49_right_eq : splitChild? row29512Orientation.signs box29512_8_gram49_run0 0 0 4 8 (-103116809605574) true = box29512_8_gram49_right := by decide +kernel

private def box29512_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram49_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140))).map Grid.toRows)
private def box29512_8_gram50_run0 : Option (Grid 12) := box29512_8_gram50_run0Rows.map Grid.ofRows
private theorem box29512_8_gram50_run0_eq : (box29512_8_gram49_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140)) = box29512_8_gram50_run0 := by decide +kernel

private theorem box29512_8_gram50_run : box29512_8_gram49_left.bind (run row29512Orientation.signs 8 0xa2832130a28487314280328083408140) = box29512_8_gram50_run0 :=
  box29512_8_gram50_run0_eq

private def box29512_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram50_run0 0 0 0 8 (173258075044097) false).map Grid.toRows)
private def box29512_8_gram50_left : Option (Grid 12) := box29512_8_gram50_leftRows.map Grid.ofRows
private theorem box29512_8_gram50_left_eq : splitChild? row29512Orientation.signs box29512_8_gram50_run0 0 0 0 8 (173258075044097) false = box29512_8_gram50_left := by decide +kernel

private def box29512_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram50_run0 0 0 0 8 (173258075044097) true).map Grid.toRows)
private def box29512_8_gram50_right : Option (Grid 12) := box29512_8_gram50_rightRows.map Grid.ofRows
private theorem box29512_8_gram50_right_eq : splitChild? row29512Orientation.signs box29512_8_gram50_run0 0 0 0 8 (173258075044097) true = box29512_8_gram50_right := by decide +kernel

private def box29512_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram50_left.bind (run row29512Orientation.signs 14 0xa165a6846481618761a5a68581a4a1846472a1327681428032808740))).map Grid.toRows)
private def box29512_8_gram51_run0 : Option (Grid 12) := box29512_8_gram51_run0Rows.map Grid.ofRows
private theorem box29512_8_gram51_run0_eq : (box29512_8_gram50_left.bind (run row29512Orientation.signs 14 0xa165a6846481618761a5a68581a4a1846472a1327681428032808740)) = box29512_8_gram51_run0 := by decide +kernel

private theorem box29512_8_gram51_run : box29512_8_gram50_left.bind (run row29512Orientation.signs 14 0xa165a6846481618761a5a68581a4a1846472a1327681428032808740) = box29512_8_gram51_run0 :=
  box29512_8_gram51_run0_eq

def box29512_8_gram51 : Tree 12 := .close 14 0xa165a6846481618761a5a68581a4a1846472a1327681428032808740
private theorem box29512_8_gram51_checked : box29512_8_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram51_run (by decide +kernel)

private def box29512_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram50_right.bind (run row29512Orientation.signs 20 0x876464818671876161a5a684647276816481a65187406420618761a5a685a1848742a13242808140))).map Grid.toRows)
private def box29512_8_gram52_run0 : Option (Grid 12) := box29512_8_gram52_run0Rows.map Grid.ofRows
private theorem box29512_8_gram52_run0_eq : (box29512_8_gram50_right.bind (run row29512Orientation.signs 20 0x876464818671876161a5a684647276816481a65187406420618761a5a685a1848742a13242808140)) = box29512_8_gram52_run0 := by decide +kernel

private theorem box29512_8_gram52_run : box29512_8_gram50_right.bind (run row29512Orientation.signs 20 0x876464818671876161a5a684647276816481a65187406420618761a5a685a1848742a13242808140) = box29512_8_gram52_run0 :=
  box29512_8_gram52_run0_eq

def box29512_8_gram52 : Tree 12 := .close 20 0x876464818671876161a5a684647276816481a65187406420618761a5a685a1848742a13242808140
private theorem box29512_8_gram52_checked : box29512_8_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram52_run (by decide +kernel)

def box29512_8_gram50 : Tree 12 := .split 8 0xa2832130a28487314280328083408140 0 8 (173258075044097) box29512_8_gram51 box29512_8_gram52
private theorem box29512_8_gram50_checked : box29512_8_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram50_run box29512_8_gram50_left_eq box29512_8_gram50_right_eq box29512_8_gram51_checked box29512_8_gram52_checked

private def box29512_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram49_right.bind (run row29512Orientation.signs 32 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a16581a4978196817681a651a740a140618761a5a16581a47681a651a041a140618761a5a16581a4a1876187a7847184a084a08276818740a2848731428083408140))).map Grid.toRows)
private def box29512_8_gram53_run0 : Option (Grid 12) := box29512_8_gram53_run0Rows.map Grid.ofRows
private theorem box29512_8_gram53_run0_eq : (box29512_8_gram49_right.bind (run row29512Orientation.signs 32 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a16581a4978196817681a651a740a140618761a5a16581a47681a651a041a140618761a5a16581a4a1876187a7847184a084a08276818740a2848731428083408140)) = box29512_8_gram53_run0 := by decide +kernel

private def box29512_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram53_run0.bind (run row29512Orientation.signs 15 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a165))).map Grid.toRows)
private def box29512_8_gram53_run32 : Option (Grid 12) := box29512_8_gram53_run32Rows.map Grid.ofRows
private theorem box29512_8_gram53_run32_eq : (box29512_8_gram53_run0.bind (run row29512Orientation.signs 15 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a165)) = box29512_8_gram53_run32 := by decide +kernel

private theorem box29512_8_gram53_run : box29512_8_gram49_right.bind (run row29512Orientation.signs 47 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a16581a4978196817681a651a740a140618761a5a16581a47681a651a041a140618761a5a16581a4a1876187a7847184a084a08276818740a2848731428083408140) = box29512_8_gram53_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a16581a4978196817681a651a740a140618761a5a16581a47681a651a041a140618761a5a16581a4a1876187a7847184a084a08276818740a2848731428083408140 box29512_8_gram53_run0_eq (box29512_8_gram53_run32_eq)

def box29512_8_gram53 : Tree 12 := .close 47 0x876176b996b797b687a6978196817681a65196b7618797b6718661a5a16581a4978196817681a651a740a140618761a5a16581a47681a651a041a140618761a5a16581a4a1876187a7847184a084a08276818740a2848731428083408140
private theorem box29512_8_gram53_checked : box29512_8_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram53_run (by decide +kernel)

def box29512_8_gram49 : Tree 12 := .split 1 0x8130 4 8 (-103116809605574) box29512_8_gram50 box29512_8_gram53
private theorem box29512_8_gram49_checked : box29512_8_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram49_run box29512_8_gram49_left_eq box29512_8_gram49_right_eq box29512_8_gram50_checked box29512_8_gram53_checked

private def box29512_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram48_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_8_gram54_run0 : Option (Grid 12) := box29512_8_gram54_run0Rows.map Grid.ofRows
private theorem box29512_8_gram54_run0_eq : (box29512_8_gram48_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_8_gram54_run0 := by decide +kernel

private theorem box29512_8_gram54_run : box29512_8_gram48_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_8_gram54_run0 :=
  box29512_8_gram54_run0_eq

private def box29512_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_run0 0 0 4 8 (-103116809605574) false).map Grid.toRows)
private def box29512_8_gram54_left : Option (Grid 12) := box29512_8_gram54_leftRows.map Grid.ofRows
private theorem box29512_8_gram54_left_eq : splitChild? row29512Orientation.signs box29512_8_gram54_run0 0 0 4 8 (-103116809605574) false = box29512_8_gram54_left := by decide +kernel

private def box29512_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_run0 0 0 4 8 (-103116809605574) true).map Grid.toRows)
private def box29512_8_gram54_right : Option (Grid 12) := box29512_8_gram54_rightRows.map Grid.ofRows
private theorem box29512_8_gram54_right_eq : splitChild? row29512Orientation.signs box29512_8_gram54_run0 0 0 4 8 (-103116809605574) true = box29512_8_gram54_right := by decide +kernel

private theorem box29512_8_gram55_run : box29512_8_gram54_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram54_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram54_left

private def box29512_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_left 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram55_left : Option (Grid 12) := box29512_8_gram55_leftRows.map Grid.ofRows
private theorem box29512_8_gram55_left_eq : splitChild? row29512Orientation.signs box29512_8_gram54_left 0 0 0 8 (195827895881971) false = box29512_8_gram55_left := by decide +kernel

private def box29512_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_left 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram55_right : Option (Grid 12) := box29512_8_gram55_rightRows.map Grid.ofRows
private theorem box29512_8_gram55_right_eq : splitChild? row29512Orientation.signs box29512_8_gram54_left 0 0 0 8 (195827895881971) true = box29512_8_gram55_right := by decide +kernel

private def box29512_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram55_left.bind (run row29512Orientation.signs 21 0xa65161a5a65161a561846481a651618761a5a685a1846472a132768187402130a2848742428032808140))).map Grid.toRows)
private def box29512_8_gram56_run0 : Option (Grid 12) := box29512_8_gram56_run0Rows.map Grid.ofRows
private theorem box29512_8_gram56_run0_eq : (box29512_8_gram55_left.bind (run row29512Orientation.signs 21 0xa65161a5a65161a561846481a651618761a5a685a1846472a132768187402130a2848742428032808140)) = box29512_8_gram56_run0 := by decide +kernel

private theorem box29512_8_gram56_run : box29512_8_gram55_left.bind (run row29512Orientation.signs 21 0xa65161a5a65161a561846481a651618761a5a685a1846472a132768187402130a2848742428032808140) = box29512_8_gram56_run0 :=
  box29512_8_gram56_run0_eq

private def box29512_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram56_run0 0 0 4 8 (-108894364977537) false).map Grid.toRows)
private def box29512_8_gram56_left : Option (Grid 12) := box29512_8_gram56_leftRows.map Grid.ofRows
private theorem box29512_8_gram56_left_eq : splitChild? row29512Orientation.signs box29512_8_gram56_run0 0 0 4 8 (-108894364977537) false = box29512_8_gram56_left := by decide +kernel

private def box29512_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram56_run0 0 0 4 8 (-108894364977537) true).map Grid.toRows)
private def box29512_8_gram56_right : Option (Grid 12) := box29512_8_gram56_rightRows.map Grid.ofRows
private theorem box29512_8_gram56_right_eq : splitChild? row29512Orientation.signs box29512_8_gram56_run0 0 0 4 8 (-108894364977537) true = box29512_8_gram56_right := by decide +kernel

private def box29512_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram56_left.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140))).map Grid.toRows)
private def box29512_8_gram57_run0 : Option (Grid 12) := box29512_8_gram57_run0Rows.map Grid.ofRows
private theorem box29512_8_gram57_run0_eq : (box29512_8_gram56_left.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140)) = box29512_8_gram57_run0 := by decide +kernel

private theorem box29512_8_gram57_run : box29512_8_gram56_left.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140) = box29512_8_gram57_run0 :=
  box29512_8_gram57_run0_eq

def box29512_8_gram57 : Tree 12 := .close 13 0x41a8817661a5a165a6847684a184618464726481428087408140
private theorem box29512_8_gram57_checked : box29512_8_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram57_run (by decide +kernel)

private def box29512_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram56_right.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140))).map Grid.toRows)
private def box29512_8_gram58_run0 : Option (Grid 12) := box29512_8_gram58_run0Rows.map Grid.ofRows
private theorem box29512_8_gram58_run0_eq : (box29512_8_gram56_right.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140)) = box29512_8_gram58_run0 := by decide +kernel

private theorem box29512_8_gram58_run : box29512_8_gram56_right.bind (run row29512Orientation.signs 13 0x41a8817661a5a165a6847684a184618464726481428087408140) = box29512_8_gram58_run0 :=
  box29512_8_gram58_run0_eq

def box29512_8_gram58 : Tree 12 := .close 13 0x41a8817661a5a165a6847684a184618464726481428087408140
private theorem box29512_8_gram58_checked : box29512_8_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram58_run (by decide +kernel)

def box29512_8_gram56 : Tree 12 := .split 21 0xa65161a5a65161a561846481a651618761a5a685a1846472a132768187402130a2848742428032808140 4 8 (-108894364977537) box29512_8_gram57 box29512_8_gram58
private theorem box29512_8_gram56_checked : box29512_8_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram56_run box29512_8_gram56_left_eq box29512_8_gram56_right_eq box29512_8_gram57_checked box29512_8_gram58_checked

private def box29512_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram55_right.bind (run row29512Orientation.signs 14 0x61a58532a685a18452a3a1322130a284874242803280834081408320))).map Grid.toRows)
private def box29512_8_gram59_run0 : Option (Grid 12) := box29512_8_gram59_run0Rows.map Grid.ofRows
private theorem box29512_8_gram59_run0_eq : (box29512_8_gram55_right.bind (run row29512Orientation.signs 14 0x61a58532a685a18452a3a1322130a284874242803280834081408320)) = box29512_8_gram59_run0 := by decide +kernel

private theorem box29512_8_gram59_run : box29512_8_gram55_right.bind (run row29512Orientation.signs 14 0x61a58532a685a18452a3a1322130a284874242803280834081408320) = box29512_8_gram59_run0 :=
  box29512_8_gram59_run0_eq

private def box29512_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram59_run0 0 0 4 8 (-108894364977537) false).map Grid.toRows)
private def box29512_8_gram59_left : Option (Grid 12) := box29512_8_gram59_leftRows.map Grid.ofRows
private theorem box29512_8_gram59_left_eq : splitChild? row29512Orientation.signs box29512_8_gram59_run0 0 0 4 8 (-108894364977537) false = box29512_8_gram59_left := by decide +kernel

private def box29512_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram59_run0 0 0 4 8 (-108894364977537) true).map Grid.toRows)
private def box29512_8_gram59_right : Option (Grid 12) := box29512_8_gram59_rightRows.map Grid.ofRows
private theorem box29512_8_gram59_right_eq : splitChild? row29512Orientation.signs box29512_8_gram59_run0 0 0 4 8 (-108894364977537) true = box29512_8_gram59_right := by decide +kernel

private def box29512_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram59_left.bind (run row29512Orientation.signs 32 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a68476847082867261726481a651872171402130321064877684708286726172768164818721714021303210648761a5a685a184618485a321837082647276818721874083408140))).map Grid.toRows)
private def box29512_8_gram60_run0 : Option (Grid 12) := box29512_8_gram60_run0Rows.map Grid.ofRows
private theorem box29512_8_gram60_run0_eq : (box29512_8_gram59_left.bind (run row29512Orientation.signs 32 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a68476847082867261726481a651872171402130321064877684708286726172768164818721714021303210648761a5a685a184618485a321837082647276818721874083408140)) = box29512_8_gram60_run0 := by decide +kernel

private def box29512_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram60_run0.bind (run row29512Orientation.signs 19 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a684768470828672))).map Grid.toRows)
private def box29512_8_gram60_run32 : Option (Grid 12) := box29512_8_gram60_run32Rows.map Grid.ofRows
private theorem box29512_8_gram60_run32_eq : (box29512_8_gram60_run0.bind (run row29512Orientation.signs 19 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a684768470828672)) = box29512_8_gram60_run32 := by decide +kernel

private theorem box29512_8_gram60_run : box29512_8_gram59_left.bind (run row29512Orientation.signs 51 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a68476847082867261726481a651872171402130321064877684708286726172768164818721714021303210648761a5a685a184618485a321837082647276818721874083408140) = box29512_8_gram60_run32 :=
  run_from_eq row29512Orientation.signs 32 19 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a68476847082867261726481a651872171402130321064877684708286726172768164818721714021303210648761a5a685a184618485a321837082647276818721874083408140 box29512_8_gram60_run0_eq (box29512_8_gram60_run32_eq)

def box29512_8_gram60 : Tree 12 := .close 51 0x7041718661a5a165a68476848672768164818761a65187217140648761a5a68476847082867261726481a651872171402130321064877684708286726172768164818721714021303210648761a5a685a184618485a321837082647276818721874083408140
private theorem box29512_8_gram60_checked : box29512_8_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram60_run (by decide +kernel)

private def box29512_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram59_right.bind (run row29512Orientation.signs 3 0x647276818740))).map Grid.toRows)
private def box29512_8_gram61_run0 : Option (Grid 12) := box29512_8_gram61_run0Rows.map Grid.ofRows
private theorem box29512_8_gram61_run0_eq : (box29512_8_gram59_right.bind (run row29512Orientation.signs 3 0x647276818740)) = box29512_8_gram61_run0 := by decide +kernel

private theorem box29512_8_gram61_run : box29512_8_gram59_right.bind (run row29512Orientation.signs 3 0x647276818740) = box29512_8_gram61_run0 :=
  box29512_8_gram61_run0_eq

private def box29512_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram61_run0 0 0 0 8 (201470351091439) false).map Grid.toRows)
private def box29512_8_gram61_left : Option (Grid 12) := box29512_8_gram61_leftRows.map Grid.ofRows
private theorem box29512_8_gram61_left_eq : splitChild? row29512Orientation.signs box29512_8_gram61_run0 0 0 0 8 (201470351091439) false = box29512_8_gram61_left := by decide +kernel

private def box29512_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram61_run0 0 0 0 8 (201470351091439) true).map Grid.toRows)
private def box29512_8_gram61_right : Option (Grid 12) := box29512_8_gram61_rightRows.map Grid.ofRows
private theorem box29512_8_gram61_right_eq : splitChild? row29512Orientation.signs box29512_8_gram61_run0 0 0 0 8 (201470351091439) true = box29512_8_gram61_right := by decide +kernel

private def box29512_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram61_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_8_gram62_run0 : Option (Grid 12) := box29512_8_gram62_run0Rows.map Grid.ofRows
private theorem box29512_8_gram62_run0_eq : (box29512_8_gram61_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_8_gram62_run0 := by decide +kernel

private theorem box29512_8_gram62_run : box29512_8_gram61_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_8_gram62_run0 :=
  box29512_8_gram62_run0_eq

def box29512_8_gram62 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_8_gram62_checked : box29512_8_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram62_run (by decide +kernel)

private def box29512_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram61_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_8_gram63_run0 : Option (Grid 12) := box29512_8_gram63_run0Rows.map Grid.ofRows
private theorem box29512_8_gram63_run0_eq : (box29512_8_gram61_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_8_gram63_run0 := by decide +kernel

private theorem box29512_8_gram63_run : box29512_8_gram61_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_8_gram63_run0 :=
  box29512_8_gram63_run0_eq

def box29512_8_gram63 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_8_gram63_checked : box29512_8_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram63_run (by decide +kernel)

def box29512_8_gram61 : Tree 12 := .split 3 0x647276818740 0 8 (201470351091439) box29512_8_gram62 box29512_8_gram63
private theorem box29512_8_gram61_checked : box29512_8_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram61_run box29512_8_gram61_left_eq box29512_8_gram61_right_eq box29512_8_gram62_checked box29512_8_gram63_checked

def box29512_8_gram59 : Tree 12 := .split 14 0x61a58532a685a18452a3a1322130a284874242803280834081408320 4 8 (-108894364977537) box29512_8_gram60 box29512_8_gram61
private theorem box29512_8_gram59_checked : box29512_8_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram59_run box29512_8_gram59_left_eq box29512_8_gram59_right_eq box29512_8_gram60_checked box29512_8_gram61_checked

def box29512_8_gram55 : Tree 12 := .split 0 0x0 0 8 (195827895881971) box29512_8_gram56 box29512_8_gram59
private theorem box29512_8_gram55_checked : box29512_8_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram55_run box29512_8_gram55_left_eq box29512_8_gram55_right_eq box29512_8_gram56_checked box29512_8_gram59_checked

private theorem box29512_8_gram64_run : box29512_8_gram54_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram54_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram54_right

private def box29512_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_right 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram64_left : Option (Grid 12) := box29512_8_gram64_leftRows.map Grid.ofRows
private theorem box29512_8_gram64_left_eq : splitChild? row29512Orientation.signs box29512_8_gram54_right 0 0 0 8 (195827895881971) false = box29512_8_gram64_left := by decide +kernel

private def box29512_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram54_right 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram64_right : Option (Grid 12) := box29512_8_gram64_rightRows.map Grid.ofRows
private theorem box29512_8_gram64_right_eq : splitChild? row29512Orientation.signs box29512_8_gram54_right 0 0 0 8 (195827895881971) true = box29512_8_gram64_right := by decide +kernel

private def box29512_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram64_left.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a651a340a140618761a5a685a184a084a082647285329781768187402130a187a784a28487424280328083408140))).map Grid.toRows)
private def box29512_8_gram65_run0 : Option (Grid 12) := box29512_8_gram65_run0Rows.map Grid.ofRows
private theorem box29512_8_gram65_run0_eq : (box29512_8_gram64_left.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a651a340a140618761a5a685a184a084a082647285329781768187402130a187a784a28487424280328083408140)) = box29512_8_gram65_run0 := by decide +kernel

private def box29512_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram65_run0.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b6))).map Grid.toRows)
private def box29512_8_gram65_run32 : Option (Grid 12) := box29512_8_gram65_run32Rows.map Grid.ofRows
private theorem box29512_8_gram65_run32_eq : (box29512_8_gram65_run0.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b6)) = box29512_8_gram65_run32 := by decide +kernel

private def box29512_8_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram65_run32.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9))).map Grid.toRows)
private def box29512_8_gram65_run64 : Option (Grid 12) := box29512_8_gram65_run64Rows.map Grid.ofRows
private theorem box29512_8_gram65_run64_eq : (box29512_8_gram65_run32.bind (run row29512Orientation.signs 32 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9)) = box29512_8_gram65_run64 := by decide +kernel

private def box29512_8_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram65_run64.bind (run row29512Orientation.signs 10 0x70617041604164316031632160216398619896b7))).map Grid.toRows)
private def box29512_8_gram65_run96 : Option (Grid 12) := box29512_8_gram65_run96Rows.map Grid.ofRows
private theorem box29512_8_gram65_run96_eq : (box29512_8_gram65_run64.bind (run row29512Orientation.signs 10 0x70617041604164316031632160216398619896b7)) = box29512_8_gram65_run96 := by decide +kernel

private theorem box29512_8_gram65_run : box29512_8_gram64_left.bind (run row29512Orientation.signs 106 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a651a340a140618761a5a685a184a084a082647285329781768187402130a187a784a28487424280328083408140) = box29512_8_gram65_run96 :=
  run_from_eq row29512Orientation.signs 32 74 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a651a340a140618761a5a685a184a084a082647285329781768187402130a187a784a28487424280328083408140 box29512_8_gram65_run0_eq (run_from_eq row29512Orientation.signs 32 42 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b6 box29512_8_gram65_run32_eq (run_from_eq row29512Orientation.signs 32 10 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9 box29512_8_gram65_run64_eq (box29512_8_gram65_run96_eq)))

def box29512_8_gram65 : Tree 12 := .close 106 0x70617041604164316031632160216398619896b7648797b671868176217661a5a165a684768471846184a65386726472879197819681648176b9639896b797b661a57684718487919781968164816381a65176b9639896b76487618797b661a5768471848791a65196b76487618797b6768487919681648196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a65196b797b661a596817681a651a340a140618761a5a685a184a084a082647285329781768187402130a187a784a28487424280328083408140
private theorem box29512_8_gram65_checked : box29512_8_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram65_run (by decide +kernel)

private def box29512_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram64_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328083408140))).map Grid.toRows)
private def box29512_8_gram66_run0 : Option (Grid 12) := box29512_8_gram66_run0Rows.map Grid.ofRows
private theorem box29512_8_gram66_run0_eq : (box29512_8_gram64_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328083408140)) = box29512_8_gram66_run0 := by decide +kernel

private theorem box29512_8_gram66_run : box29512_8_gram64_right.bind (run row29512Orientation.signs 14 0x6451618761a5a685a184a13287402130a28487424280328083408140) = box29512_8_gram66_run0 :=
  box29512_8_gram66_run0_eq

private def box29512_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram66_run0 0 0 4 8 (-97339254233611) false).map Grid.toRows)
private def box29512_8_gram66_left : Option (Grid 12) := box29512_8_gram66_leftRows.map Grid.ofRows
private theorem box29512_8_gram66_left_eq : splitChild? row29512Orientation.signs box29512_8_gram66_run0 0 0 4 8 (-97339254233611) false = box29512_8_gram66_left := by decide +kernel

private def box29512_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram66_run0 0 0 4 8 (-97339254233611) true).map Grid.toRows)
private def box29512_8_gram66_right : Option (Grid 12) := box29512_8_gram66_rightRows.map Grid.ofRows
private theorem box29512_8_gram66_right_eq : splitChild? row29512Orientation.signs box29512_8_gram66_run0 0 0 4 8 (-97339254233611) true = box29512_8_gram66_right := by decide +kernel

private def box29512_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram66_left.bind (run row29512Orientation.signs 2 0x76846481))).map Grid.toRows)
private def box29512_8_gram67_run0 : Option (Grid 12) := box29512_8_gram67_run0Rows.map Grid.ofRows
private theorem box29512_8_gram67_run0_eq : (box29512_8_gram66_left.bind (run row29512Orientation.signs 2 0x76846481)) = box29512_8_gram67_run0 := by decide +kernel

private theorem box29512_8_gram67_run : box29512_8_gram66_left.bind (run row29512Orientation.signs 2 0x76846481) = box29512_8_gram67_run0 :=
  box29512_8_gram67_run0_eq

private def box29512_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram67_run0 0 0 0 8 (201470351091439) false).map Grid.toRows)
private def box29512_8_gram67_left : Option (Grid 12) := box29512_8_gram67_leftRows.map Grid.ofRows
private theorem box29512_8_gram67_left_eq : splitChild? row29512Orientation.signs box29512_8_gram67_run0 0 0 0 8 (201470351091439) false = box29512_8_gram67_left := by decide +kernel

private def box29512_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram67_run0 0 0 0 8 (201470351091439) true).map Grid.toRows)
private def box29512_8_gram67_right : Option (Grid 12) := box29512_8_gram67_rightRows.map Grid.ofRows
private theorem box29512_8_gram67_right_eq : splitChild? row29512Orientation.signs box29512_8_gram67_run0 0 0 0 8 (201470351091439) true = box29512_8_gram67_right := by decide +kernel

private def box29512_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_8_gram68_run0 : Option (Grid 12) := box29512_8_gram68_run0Rows.map Grid.ofRows
private theorem box29512_8_gram68_run0_eq : (box29512_8_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_8_gram68_run0 := by decide +kernel

private theorem box29512_8_gram68_run : box29512_8_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_8_gram68_run0 :=
  box29512_8_gram68_run0_eq

def box29512_8_gram68 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_8_gram68_checked : box29512_8_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram68_run (by decide +kernel)

private def box29512_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram67_right.bind (run row29512Orientation.signs 6 0xa165a684a184618464724280))).map Grid.toRows)
private def box29512_8_gram69_run0 : Option (Grid 12) := box29512_8_gram69_run0Rows.map Grid.ofRows
private theorem box29512_8_gram69_run0_eq : (box29512_8_gram67_right.bind (run row29512Orientation.signs 6 0xa165a684a184618464724280)) = box29512_8_gram69_run0 := by decide +kernel

private theorem box29512_8_gram69_run : box29512_8_gram67_right.bind (run row29512Orientation.signs 6 0xa165a684a184618464724280) = box29512_8_gram69_run0 :=
  box29512_8_gram69_run0_eq

def box29512_8_gram69 : Tree 12 := .close 6 0xa165a684a184618464724280
private theorem box29512_8_gram69_checked : box29512_8_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram69_run (by decide +kernel)

def box29512_8_gram67 : Tree 12 := .split 2 0x76846481 0 8 (201470351091439) box29512_8_gram68 box29512_8_gram69
private theorem box29512_8_gram67_checked : box29512_8_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram67_run box29512_8_gram67_left_eq box29512_8_gram67_right_eq box29512_8_gram68_checked box29512_8_gram69_checked

private def box29512_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram66_right.bind (run row29512Orientation.signs 32 0x8674647287916481867176b996b797b67684718487919681648176b996b797b661a5768496816481a65196b797b661a57684618496816481a65196b7648797b661a5a6847684a184618464729781968176816481428087408140))).map Grid.toRows)
private def box29512_8_gram70_run0 : Option (Grid 12) := box29512_8_gram70_run0Rows.map Grid.ofRows
private theorem box29512_8_gram70_run0_eq : (box29512_8_gram66_right.bind (run row29512Orientation.signs 32 0x8674647287916481867176b996b797b67684718487919681648176b996b797b661a5768496816481a65196b797b661a57684618496816481a65196b7648797b661a5a6847684a184618464729781968176816481428087408140)) = box29512_8_gram70_run0 := by decide +kernel

private def box29512_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram70_run0.bind (run row29512Orientation.signs 13 0x8674647287916481867176b996b797b676847184879196816481))).map Grid.toRows)
private def box29512_8_gram70_run32 : Option (Grid 12) := box29512_8_gram70_run32Rows.map Grid.ofRows
private theorem box29512_8_gram70_run32_eq : (box29512_8_gram70_run0.bind (run row29512Orientation.signs 13 0x8674647287916481867176b996b797b676847184879196816481)) = box29512_8_gram70_run32 := by decide +kernel

private theorem box29512_8_gram70_run : box29512_8_gram66_right.bind (run row29512Orientation.signs 45 0x8674647287916481867176b996b797b67684718487919681648176b996b797b661a5768496816481a65196b797b661a57684618496816481a65196b7648797b661a5a6847684a184618464729781968176816481428087408140) = box29512_8_gram70_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x8674647287916481867176b996b797b67684718487919681648176b996b797b661a5768496816481a65196b797b661a57684618496816481a65196b7648797b661a5a6847684a184618464729781968176816481428087408140 box29512_8_gram70_run0_eq (box29512_8_gram70_run32_eq)

def box29512_8_gram70 : Tree 12 := .close 45 0x8674647287916481867176b996b797b67684718487919681648176b996b797b661a5768496816481a65196b797b661a57684618496816481a65196b7648797b661a5a6847684a184618464729781968176816481428087408140
private theorem box29512_8_gram70_checked : box29512_8_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram70_run (by decide +kernel)

def box29512_8_gram66 : Tree 12 := .split 14 0x6451618761a5a685a184a13287402130a28487424280328083408140 4 8 (-97339254233611) box29512_8_gram67 box29512_8_gram70
private theorem box29512_8_gram66_checked : box29512_8_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram66_run box29512_8_gram66_left_eq box29512_8_gram66_right_eq box29512_8_gram67_checked box29512_8_gram70_checked

def box29512_8_gram64 : Tree 12 := .split 0 0x0 0 8 (195827895881971) box29512_8_gram65 box29512_8_gram66
private theorem box29512_8_gram64_checked : box29512_8_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram64_run box29512_8_gram64_left_eq box29512_8_gram64_right_eq box29512_8_gram65_checked box29512_8_gram66_checked

def box29512_8_gram54 : Tree 12 := .split 2 0x81308320 4 8 (-103116809605574) box29512_8_gram55 box29512_8_gram64
private theorem box29512_8_gram54_checked : box29512_8_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram54_run box29512_8_gram54_left_eq box29512_8_gram54_right_eq box29512_8_gram55_checked box29512_8_gram64_checked

def box29512_8_gram48 : Tree 12 := .split 1 0x8374 0 8 (184542985463034) box29512_8_gram49 box29512_8_gram54
private theorem box29512_8_gram48_checked : box29512_8_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram48_run box29512_8_gram48_left_eq box29512_8_gram48_right_eq box29512_8_gram49_checked box29512_8_gram54_checked

private theorem box29512_8_gram71_run : box29512_8_gram47_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram47_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram47_right

private def box29512_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram47_right 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram71_left : Option (Grid 12) := box29512_8_gram71_leftRows.map Grid.ofRows
private theorem box29512_8_gram71_left_eq : splitChild? row29512Orientation.signs box29512_8_gram47_right 0 0 0 8 (184542985463034) false = box29512_8_gram71_left := by decide +kernel

private def box29512_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram47_right 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram71_right : Option (Grid 12) := box29512_8_gram71_rightRows.map Grid.ofRows
private theorem box29512_8_gram71_right_eq : splitChild? row29512Orientation.signs box29512_8_gram47_right 0 0 0 8 (184542985463034) true = box29512_8_gram71_right := by decide +kernel

private def box29512_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram71_left.bind (run row29512Orientation.signs 4 0x8731834081408130))).map Grid.toRows)
private def box29512_8_gram72_run0 : Option (Grid 12) := box29512_8_gram72_run0Rows.map Grid.ofRows
private theorem box29512_8_gram72_run0_eq : (box29512_8_gram71_left.bind (run row29512Orientation.signs 4 0x8731834081408130)) = box29512_8_gram72_run0 := by decide +kernel

private theorem box29512_8_gram72_run : box29512_8_gram71_left.bind (run row29512Orientation.signs 4 0x8731834081408130) = box29512_8_gram72_run0 :=
  box29512_8_gram72_run0_eq

private def box29512_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram72_run0 0 0 4 8 (-80006588117722) false).map Grid.toRows)
private def box29512_8_gram72_left : Option (Grid 12) := box29512_8_gram72_leftRows.map Grid.ofRows
private theorem box29512_8_gram72_left_eq : splitChild? row29512Orientation.signs box29512_8_gram72_run0 0 0 4 8 (-80006588117722) false = box29512_8_gram72_left := by decide +kernel

private def box29512_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram72_run0 0 0 4 8 (-80006588117722) true).map Grid.toRows)
private def box29512_8_gram72_right : Option (Grid 12) := box29512_8_gram72_rightRows.map Grid.ofRows
private theorem box29512_8_gram72_right_eq : splitChild? row29512Orientation.signs box29512_8_gram72_run0 0 0 4 8 (-80006588117722) true = box29512_8_gram72_right := by decide +kernel

private def box29512_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram72_left.bind (run row29512Orientation.signs 19 0x817661a581a47681a651a14061a5a165a184a084a1876187a087a685a7847184768287408140))).map Grid.toRows)
private def box29512_8_gram73_run0 : Option (Grid 12) := box29512_8_gram73_run0Rows.map Grid.ofRows
private theorem box29512_8_gram73_run0_eq : (box29512_8_gram72_left.bind (run row29512Orientation.signs 19 0x817661a581a47681a651a14061a5a165a184a084a1876187a087a685a7847184768287408140)) = box29512_8_gram73_run0 := by decide +kernel

private theorem box29512_8_gram73_run : box29512_8_gram72_left.bind (run row29512Orientation.signs 19 0x817661a581a47681a651a14061a5a165a184a084a1876187a087a685a7847184768287408140) = box29512_8_gram73_run0 :=
  box29512_8_gram73_run0_eq

def box29512_8_gram73 : Tree 12 := .close 19 0x817661a581a47681a651a14061a5a165a184a084a1876187a087a685a7847184768287408140
private theorem box29512_8_gram73_checked : box29512_8_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram73_run (by decide +kernel)

private def box29512_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram72_right.bind (run row29512Orientation.signs 11 0x41a881a7a165a184a1876187a7847184768287408140))).map Grid.toRows)
private def box29512_8_gram74_run0 : Option (Grid 12) := box29512_8_gram74_run0Rows.map Grid.ofRows
private theorem box29512_8_gram74_run0_eq : (box29512_8_gram72_right.bind (run row29512Orientation.signs 11 0x41a881a7a165a184a1876187a7847184768287408140)) = box29512_8_gram74_run0 := by decide +kernel

private theorem box29512_8_gram74_run : box29512_8_gram72_right.bind (run row29512Orientation.signs 11 0x41a881a7a165a184a1876187a7847184768287408140) = box29512_8_gram74_run0 :=
  box29512_8_gram74_run0_eq

def box29512_8_gram74 : Tree 12 := .close 11 0x41a881a7a165a184a1876187a7847184768287408140
private theorem box29512_8_gram74_checked : box29512_8_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram74_run (by decide +kernel)

def box29512_8_gram72 : Tree 12 := .split 4 0x8731834081408130 4 8 (-80006588117722) box29512_8_gram73 box29512_8_gram74
private theorem box29512_8_gram72_checked : box29512_8_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram72_run box29512_8_gram72_left_eq box29512_8_gram72_right_eq box29512_8_gram73_checked box29512_8_gram74_checked

private def box29512_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram71_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_8_gram75_run0 : Option (Grid 12) := box29512_8_gram75_run0Rows.map Grid.ofRows
private theorem box29512_8_gram75_run0_eq : (box29512_8_gram71_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_8_gram75_run0 := by decide +kernel

private theorem box29512_8_gram75_run : box29512_8_gram71_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_8_gram75_run0 :=
  box29512_8_gram75_run0_eq

private def box29512_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram75_run0 0 0 4 8 (-80006588117722) false).map Grid.toRows)
private def box29512_8_gram75_left : Option (Grid 12) := box29512_8_gram75_leftRows.map Grid.ofRows
private theorem box29512_8_gram75_left_eq : splitChild? row29512Orientation.signs box29512_8_gram75_run0 0 0 4 8 (-80006588117722) false = box29512_8_gram75_left := by decide +kernel

private def box29512_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram75_run0 0 0 4 8 (-80006588117722) true).map Grid.toRows)
private def box29512_8_gram75_right : Option (Grid 12) := box29512_8_gram75_rightRows.map Grid.ofRows
private theorem box29512_8_gram75_right_eq : splitChild? row29512Orientation.signs box29512_8_gram75_run0 0 0 4 8 (-80006588117722) true = box29512_8_gram75_right := by decide +kernel

private theorem box29512_8_gram76_run : box29512_8_gram75_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram75_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram75_left

private def box29512_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram75_left 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram76_left : Option (Grid 12) := box29512_8_gram76_leftRows.map Grid.ofRows
private theorem box29512_8_gram76_left_eq : splitChild? row29512Orientation.signs box29512_8_gram75_left 0 0 0 8 (195827895881971) false = box29512_8_gram76_left := by decide +kernel

private def box29512_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram75_left 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram76_right : Option (Grid 12) := box29512_8_gram76_rightRows.map Grid.ofRows
private theorem box29512_8_gram76_right_eq : splitChild? row29512Orientation.signs box29512_8_gram75_left 0 0 0 8 (195827895881971) true = box29512_8_gram76_right := by decide +kernel

private def box29512_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram76_left.bind (run row29512Orientation.signs 32 0x84728762867176b996b797b661a5978196817681a651a140618761a5a1847184a084a653a0827681638187406320a1876187a685a784a284718487424280834081408130))).map Grid.toRows)
private def box29512_8_gram77_run0 : Option (Grid 12) := box29512_8_gram77_run0Rows.map Grid.ofRows
private theorem box29512_8_gram77_run0_eq : (box29512_8_gram76_left.bind (run row29512Orientation.signs 32 0x84728762867176b996b797b661a5978196817681a651a140618761a5a1847184a084a653a0827681638187406320a1876187a685a784a284718487424280834081408130)) = box29512_8_gram77_run0 := by decide +kernel

private def box29512_8_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram77_run0.bind (run row29512Orientation.signs 2 0x84728762))).map Grid.toRows)
private def box29512_8_gram77_run32 : Option (Grid 12) := box29512_8_gram77_run32Rows.map Grid.ofRows
private theorem box29512_8_gram77_run32_eq : (box29512_8_gram77_run0.bind (run row29512Orientation.signs 2 0x84728762)) = box29512_8_gram77_run32 := by decide +kernel

private theorem box29512_8_gram77_run : box29512_8_gram76_left.bind (run row29512Orientation.signs 34 0x84728762867176b996b797b661a5978196817681a651a140618761a5a1847184a084a653a0827681638187406320a1876187a685a784a284718487424280834081408130) = box29512_8_gram77_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x84728762867176b996b797b661a5978196817681a651a140618761a5a1847184a084a653a0827681638187406320a1876187a685a784a284718487424280834081408130 box29512_8_gram77_run0_eq (box29512_8_gram77_run32_eq)

def box29512_8_gram77 : Tree 12 := .close 34 0x84728762867176b996b797b661a5978196817681a651a140618761a5a1847184a084a653a0827681638187406320a1876187a685a784a284718487424280834081408130
private theorem box29512_8_gram77_checked : box29512_8_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram77_run (by decide +kernel)

private def box29512_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram76_right.bind (run row29512Orientation.signs 32 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b66084968196b797b67684648196b7648797b661a5768496816481a651a1406487618761a5a685a184a084a174a0746472978176818740a7848742428081408130))).map Grid.toRows)
private def box29512_8_gram78_run0 : Option (Grid 12) := box29512_8_gram78_run0Rows.map Grid.ofRows
private theorem box29512_8_gram78_run0_eq : (box29512_8_gram76_right.bind (run row29512Orientation.signs 32 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b66084968196b797b67684648196b7648797b661a5768496816481a651a1406487618761a5a685a184a084a174a0746472978176818740a7848742428081408130)) = box29512_8_gram78_run0 := by decide +kernel

private def box29512_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram78_run0.bind (run row29512Orientation.signs 17 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b6))).map Grid.toRows)
private def box29512_8_gram78_run32 : Option (Grid 12) := box29512_8_gram78_run32Rows.map Grid.ofRows
private theorem box29512_8_gram78_run32_eq : (box29512_8_gram78_run0.bind (run row29512Orientation.signs 17 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b6)) = box29512_8_gram78_run32 := by decide +kernel

private theorem box29512_8_gram78_run : box29512_8_gram76_right.bind (run row29512Orientation.signs 49 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b66084968196b797b67684648196b7648797b661a5768496816481a651a1406487618761a5a685a184a084a174a0746472978176818740a7848742428081408130) = box29512_8_gram78_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b66084968196b797b67684648196b7648797b661a5768496816481a651a1406487618761a5a685a184a084a174a0746472978176818740a7848742428081408130 box29512_8_gram78_run0_eq (box29512_8_gram78_run32_eq)

def box29512_8_gram78 : Tree 12 := .close 49 0x87646472648186718761874076b996b7618797b6768471847062879176b996b797b66084968196b797b67684648196b7648797b661a5768496816481a651a1406487618761a5a685a184a084a174a0746472978176818740a7848742428081408130
private theorem box29512_8_gram78_checked : box29512_8_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram78_run (by decide +kernel)

def box29512_8_gram76 : Tree 12 := .split 0 0x0 0 8 (195827895881971) box29512_8_gram77 box29512_8_gram78
private theorem box29512_8_gram76_checked : box29512_8_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram76_run box29512_8_gram76_left_eq box29512_8_gram76_right_eq box29512_8_gram77_checked box29512_8_gram78_checked

private def box29512_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram75_right.bind (run row29512Orientation.signs 6 0xa284a2538742428032808340))).map Grid.toRows)
private def box29512_8_gram79_run0 : Option (Grid 12) := box29512_8_gram79_run0Rows.map Grid.ofRows
private theorem box29512_8_gram79_run0_eq : (box29512_8_gram75_right.bind (run row29512Orientation.signs 6 0xa284a2538742428032808340)) = box29512_8_gram79_run0 := by decide +kernel

private theorem box29512_8_gram79_run : box29512_8_gram75_right.bind (run row29512Orientation.signs 6 0xa284a2538742428032808340) = box29512_8_gram79_run0 :=
  box29512_8_gram79_run0_eq

private def box29512_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram79_run0 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box29512_8_gram79_left : Option (Grid 12) := box29512_8_gram79_leftRows.map Grid.ofRows
private theorem box29512_8_gram79_left_eq : splitChild? row29512Orientation.signs box29512_8_gram79_run0 0 0 0 8 (195827895881971) false = box29512_8_gram79_left := by decide +kernel

private def box29512_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram79_run0 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box29512_8_gram79_right : Option (Grid 12) := box29512_8_gram79_rightRows.map Grid.ofRows
private theorem box29512_8_gram79_right_eq : splitChild? row29512Orientation.signs box29512_8_gram79_run0 0 0 0 8 (195827895881971) true = box29512_8_gram79_right := by decide +kernel

private def box29512_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram79_left.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a140a130a685a084a082874081408130))).map Grid.toRows)
private def box29512_8_gram80_run0 : Option (Grid 12) := box29512_8_gram80_run0Rows.map Grid.ofRows
private theorem box29512_8_gram80_run0_eq : (box29512_8_gram79_left.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a140a130a685a084a082874081408130)) = box29512_8_gram80_run0 := by decide +kernel

private theorem box29512_8_gram80_run : box29512_8_gram79_left.bind (run row29512Orientation.signs 15 0x76b996b797b697819681768161a5a140a130a685a084a082874081408130) = box29512_8_gram80_run0 :=
  box29512_8_gram80_run0_eq

def box29512_8_gram80 : Tree 12 := .close 15 0x76b996b797b697819681768161a5a140a130a685a084a082874081408130
private theorem box29512_8_gram80_checked : box29512_8_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram80_run (by decide +kernel)

private def box29512_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram79_right.bind (run row29512Orientation.signs 17 0x867176b996b797b69681768161a5a1849781a1876187a685a7847184874081408130))).map Grid.toRows)
private def box29512_8_gram81_run0 : Option (Grid 12) := box29512_8_gram81_run0Rows.map Grid.ofRows
private theorem box29512_8_gram81_run0_eq : (box29512_8_gram79_right.bind (run row29512Orientation.signs 17 0x867176b996b797b69681768161a5a1849781a1876187a685a7847184874081408130)) = box29512_8_gram81_run0 := by decide +kernel

private theorem box29512_8_gram81_run : box29512_8_gram79_right.bind (run row29512Orientation.signs 17 0x867176b996b797b69681768161a5a1849781a1876187a685a7847184874081408130) = box29512_8_gram81_run0 :=
  box29512_8_gram81_run0_eq

def box29512_8_gram81 : Tree 12 := .close 17 0x867176b996b797b69681768161a5a1849781a1876187a685a7847184874081408130
private theorem box29512_8_gram81_checked : box29512_8_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram81_run (by decide +kernel)

def box29512_8_gram79 : Tree 12 := .split 6 0xa284a2538742428032808340 0 8 (195827895881971) box29512_8_gram80 box29512_8_gram81
private theorem box29512_8_gram79_checked : box29512_8_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram79_run box29512_8_gram79_left_eq box29512_8_gram79_right_eq box29512_8_gram80_checked box29512_8_gram81_checked

def box29512_8_gram75 : Tree 12 := .split 1 0x8320 4 8 (-80006588117722) box29512_8_gram76 box29512_8_gram79
private theorem box29512_8_gram75_checked : box29512_8_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram75_run box29512_8_gram75_left_eq box29512_8_gram75_right_eq box29512_8_gram76_checked box29512_8_gram79_checked

def box29512_8_gram71 : Tree 12 := .split 0 0x0 0 8 (184542985463034) box29512_8_gram72 box29512_8_gram75
private theorem box29512_8_gram71_checked : box29512_8_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram71_run box29512_8_gram71_left_eq box29512_8_gram71_right_eq box29512_8_gram72_checked box29512_8_gram75_checked

def box29512_8_gram47 : Tree 12 := .split 0 0x0 4 8 (-91561698861648) box29512_8_gram48 box29512_8_gram71
private theorem box29512_8_gram47_checked : box29512_8_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram47_run box29512_8_gram47_left_eq box29512_8_gram47_right_eq box29512_8_gram48_checked box29512_8_gram71_checked

def box29512_8_gram39 : Tree 12 := .split 0 0x0 0 8 (161973164625161) box29512_8_gram40 box29512_8_gram47
theorem box29512_8_gram39_checked : box29512_8_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram39_run box29512_8_gram39_left_eq box29512_8_gram39_right_eq box29512_8_gram40_checked box29512_8_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
