module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_4_gram74_run0 : Option (Grid 12) := box27031_4_gram74_run0Rows.map Grid.ofRows
private theorem box27031_4_gram74_run0_eq : (box27031_4_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram74_run0 := by decide +kernel

private theorem box27031_4_gram74_run : box27031_4_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram74_run0 :=
  box27031_4_gram74_run0_eq

private def box27031_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram74_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27031_4_gram74_left : Option (Grid 12) := box27031_4_gram74_leftRows.map Grid.ofRows
private theorem box27031_4_gram74_left_eq : splitChild? row27031Orientation.signs box27031_4_gram74_run0 0 0 4 7 (-111770001300544) false = box27031_4_gram74_left := by decide +kernel

private def box27031_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram74_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27031_4_gram74_right : Option (Grid 12) := box27031_4_gram74_rightRows.map Grid.ofRows
private theorem box27031_4_gram74_right_eq : splitChild? row27031Orientation.signs box27031_4_gram74_run0 0 0 4 7 (-111770001300544) true = box27031_4_gram74_right := by decide +kernel

private def box27031_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram74_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_4_gram75_run0 : Option (Grid 12) := box27031_4_gram75_run0Rows.map Grid.ofRows
private theorem box27031_4_gram75_run0_eq : (box27031_4_gram74_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_4_gram75_run0 := by decide +kernel

private theorem box27031_4_gram75_run : box27031_4_gram74_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_4_gram75_run0 :=
  box27031_4_gram75_run0_eq

private def box27031_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram75_run0 0 0 0 10 (-158135183724394) false).map Grid.toRows)
private def box27031_4_gram75_left : Option (Grid 12) := box27031_4_gram75_leftRows.map Grid.ofRows
private theorem box27031_4_gram75_left_eq : splitChild? row27031Orientation.signs box27031_4_gram75_run0 0 0 0 10 (-158135183724394) false = box27031_4_gram75_left := by decide +kernel

private def box27031_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram75_run0 0 0 0 10 (-158135183724394) true).map Grid.toRows)
private def box27031_4_gram75_right : Option (Grid 12) := box27031_4_gram75_rightRows.map Grid.ofRows
private theorem box27031_4_gram75_right_eq : splitChild? row27031Orientation.signs box27031_4_gram75_run0 0 0 0 10 (-158135183724394) true = box27031_4_gram75_right := by decide +kernel

private def box27031_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram75_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_4_gram76_run0 : Option (Grid 12) := box27031_4_gram76_run0Rows.map Grid.ofRows
private theorem box27031_4_gram76_run0_eq : (box27031_4_gram75_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_4_gram76_run0 := by decide +kernel

private theorem box27031_4_gram76_run : box27031_4_gram75_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_4_gram76_run0 :=
  box27031_4_gram76_run0_eq

private def box27031_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram76_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram76_left : Option (Grid 12) := box27031_4_gram76_leftRows.map Grid.ofRows
private theorem box27031_4_gram76_left_eq : splitChild? row27031Orientation.signs box27031_4_gram76_run0 0 0 0 7 (158702531986860) false = box27031_4_gram76_left := by decide +kernel

private def box27031_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram76_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram76_right : Option (Grid 12) := box27031_4_gram76_rightRows.map Grid.ofRows
private theorem box27031_4_gram76_right_eq : splitChild? row27031Orientation.signs box27031_4_gram76_run0 0 0 0 7 (158702531986860) true = box27031_4_gram76_right := by decide +kernel

private def box27031_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram76_left.bind (run row27031Orientation.signs 2 0xa320a270))).map Grid.toRows)
private def box27031_4_gram77_run0 : Option (Grid 12) := box27031_4_gram77_run0Rows.map Grid.ofRows
private theorem box27031_4_gram77_run0_eq : (box27031_4_gram76_left.bind (run row27031Orientation.signs 2 0xa320a270)) = box27031_4_gram77_run0 := by decide +kernel

private theorem box27031_4_gram77_run : box27031_4_gram76_left.bind (run row27031Orientation.signs 2 0xa320a270) = box27031_4_gram77_run0 :=
  box27031_4_gram77_run0_eq

private def box27031_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram77_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram77_left : Option (Grid 12) := box27031_4_gram77_leftRows.map Grid.ofRows
private theorem box27031_4_gram77_left_eq : splitChild? row27031Orientation.signs box27031_4_gram77_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram77_left := by decide +kernel

private def box27031_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram77_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram77_right : Option (Grid 12) := box27031_4_gram77_rightRows.map Grid.ofRows
private theorem box27031_4_gram77_right_eq : splitChild? row27031Orientation.signs box27031_4_gram77_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram77_right := by decide +kernel

private def box27031_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram77_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_4_gram78_run0 : Option (Grid 12) := box27031_4_gram78_run0Rows.map Grid.ofRows
private theorem box27031_4_gram78_run0_eq : (box27031_4_gram77_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_4_gram78_run0 := by decide +kernel

private theorem box27031_4_gram78_run : box27031_4_gram77_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_4_gram78_run0 :=
  box27031_4_gram78_run0_eq

private def box27031_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram78_run0 0 0 0 10 (-181885123198786) false).map Grid.toRows)
private def box27031_4_gram78_left : Option (Grid 12) := box27031_4_gram78_leftRows.map Grid.ofRows
private theorem box27031_4_gram78_left_eq : splitChild? row27031Orientation.signs box27031_4_gram78_run0 0 0 0 10 (-181885123198786) false = box27031_4_gram78_left := by decide +kernel

private def box27031_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram78_run0 0 0 0 10 (-181885123198786) true).map Grid.toRows)
private def box27031_4_gram78_right : Option (Grid 12) := box27031_4_gram78_rightRows.map Grid.ofRows
private theorem box27031_4_gram78_right_eq : splitChild? row27031Orientation.signs box27031_4_gram78_run0 0 0 0 10 (-181885123198786) true = box27031_4_gram78_right := by decide +kernel

private def box27031_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram78_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_4_gram79_run0 : Option (Grid 12) := box27031_4_gram79_run0Rows.map Grid.ofRows
private theorem box27031_4_gram79_run0_eq : (box27031_4_gram78_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_4_gram79_run0 := by decide +kernel

private theorem box27031_4_gram79_run : box27031_4_gram78_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_4_gram79_run0 :=
  box27031_4_gram79_run0_eq

def box27031_4_gram79 : Tree 12 := .close 1 0xa210
private theorem box27031_4_gram79_checked : box27031_4_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram79_run (by decide +kernel)

private def box27031_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram78_right.bind (run row27031Orientation.signs 24 0x3120214042102143324021304210214342313240429792a1423121502130429750a1a97132a0a130a320a270a230a310))).map Grid.toRows)
private def box27031_4_gram80_run0 : Option (Grid 12) := box27031_4_gram80_run0Rows.map Grid.ofRows
private theorem box27031_4_gram80_run0_eq : (box27031_4_gram78_right.bind (run row27031Orientation.signs 24 0x3120214042102143324021304210214342313240429792a1423121502130429750a1a97132a0a130a320a270a230a310)) = box27031_4_gram80_run0 := by decide +kernel

private theorem box27031_4_gram80_run : box27031_4_gram78_right.bind (run row27031Orientation.signs 24 0x3120214042102143324021304210214342313240429792a1423121502130429750a1a97132a0a130a320a270a230a310) = box27031_4_gram80_run0 :=
  box27031_4_gram80_run0_eq

def box27031_4_gram80 : Tree 12 := .close 24 0x3120214042102143324021304210214342313240429792a1423121502130429750a1a97132a0a130a320a270a230a310
private theorem box27031_4_gram80_checked : box27031_4_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram80_run (by decide +kernel)

def box27031_4_gram78 : Tree 12 := .split 3 0x917471947140 0 10 (-181885123198786) box27031_4_gram79 box27031_4_gram80
private theorem box27031_4_gram78_checked : box27031_4_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram77_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram78_run box27031_4_gram78_left_eq box27031_4_gram78_right_eq box27031_4_gram79_checked box27031_4_gram80_checked

private theorem box27031_4_gram81_run : box27031_4_gram77_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram77_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram77_right

private def box27031_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram77_right 0 0 0 10 (-181885123198786) false).map Grid.toRows)
private def box27031_4_gram81_left : Option (Grid 12) := box27031_4_gram81_leftRows.map Grid.ofRows
private theorem box27031_4_gram81_left_eq : splitChild? row27031Orientation.signs box27031_4_gram77_right 0 0 0 10 (-181885123198786) false = box27031_4_gram81_left := by decide +kernel

private def box27031_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram77_right 0 0 0 10 (-181885123198786) true).map Grid.toRows)
private def box27031_4_gram81_right : Option (Grid 12) := box27031_4_gram81_rightRows.map Grid.ofRows
private theorem box27031_4_gram81_right_eq : splitChild? row27031Orientation.signs box27031_4_gram77_right 0 0 0 10 (-181885123198786) true = box27031_4_gram81_right := by decide +kernel

private def box27031_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram81_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_4_gram82_run0 : Option (Grid 12) := box27031_4_gram82_run0Rows.map Grid.ofRows
private theorem box27031_4_gram82_run0_eq : (box27031_4_gram81_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_4_gram82_run0 := by decide +kernel

private theorem box27031_4_gram82_run : box27031_4_gram81_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_4_gram82_run0 :=
  box27031_4_gram82_run0_eq

def box27031_4_gram82 : Tree 12 := .close 1 0xa210
private theorem box27031_4_gram82_checked : box27031_4_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram82_run (by decide +kernel)

private def box27031_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram81_right.bind (run row27031Orientation.signs 19 0x40323241423132a021505240214042302130a32042a750a1a43132a0a470a270a230a130a310))).map Grid.toRows)
private def box27031_4_gram83_run0 : Option (Grid 12) := box27031_4_gram83_run0Rows.map Grid.ofRows
private theorem box27031_4_gram83_run0_eq : (box27031_4_gram81_right.bind (run row27031Orientation.signs 19 0x40323241423132a021505240214042302130a32042a750a1a43132a0a470a270a230a130a310)) = box27031_4_gram83_run0 := by decide +kernel

private theorem box27031_4_gram83_run : box27031_4_gram81_right.bind (run row27031Orientation.signs 19 0x40323241423132a021505240214042302130a32042a750a1a43132a0a470a270a230a130a310) = box27031_4_gram83_run0 :=
  box27031_4_gram83_run0_eq

def box27031_4_gram83 : Tree 12 := .close 19 0x40323241423132a021505240214042302130a32042a750a1a43132a0a470a270a230a130a310
private theorem box27031_4_gram83_checked : box27031_4_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram81_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram83_run (by decide +kernel)

def box27031_4_gram81 : Tree 12 := .split 0 0x0 0 10 (-181885123198786) box27031_4_gram82 box27031_4_gram83
private theorem box27031_4_gram81_checked : box27031_4_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram81_run box27031_4_gram81_left_eq box27031_4_gram81_right_eq box27031_4_gram82_checked box27031_4_gram83_checked

def box27031_4_gram77 : Tree 12 := .split 2 0xa320a270 4 7 (-158702531986861) box27031_4_gram78 box27031_4_gram81
private theorem box27031_4_gram77_checked : box27031_4_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram76_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram77_run box27031_4_gram77_left_eq box27031_4_gram77_right_eq box27031_4_gram78_checked box27031_4_gram81_checked

private def box27031_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram76_right.bind (run row27031Orientation.signs 15 0xa271a23071302130a320732032a7a230a341a130a320a270327073407320))).map Grid.toRows)
private def box27031_4_gram84_run0 : Option (Grid 12) := box27031_4_gram84_run0Rows.map Grid.ofRows
private theorem box27031_4_gram84_run0_eq : (box27031_4_gram76_right.bind (run row27031Orientation.signs 15 0xa271a23071302130a320732032a7a230a341a130a320a270327073407320)) = box27031_4_gram84_run0 := by decide +kernel

private theorem box27031_4_gram84_run : box27031_4_gram76_right.bind (run row27031Orientation.signs 15 0xa271a23071302130a320732032a7a230a341a130a320a270327073407320) = box27031_4_gram84_run0 :=
  box27031_4_gram84_run0_eq

def box27031_4_gram84 : Tree 12 := .close 15 0xa271a23071302130a320732032a7a230a341a130a320a270327073407320
private theorem box27031_4_gram84_checked : box27031_4_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram84_run (by decide +kernel)

def box27031_4_gram76 : Tree 12 := .split 1 0xa410 0 7 (158702531986860) box27031_4_gram77 box27031_4_gram84
private theorem box27031_4_gram76_checked : box27031_4_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram76_run box27031_4_gram76_left_eq box27031_4_gram76_right_eq box27031_4_gram77_checked box27031_4_gram84_checked

private theorem box27031_4_gram85_run : box27031_4_gram75_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram75_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram75_right

private def box27031_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram75_right 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram85_left : Option (Grid 12) := box27031_4_gram85_leftRows.map Grid.ofRows
private theorem box27031_4_gram85_left_eq : splitChild? row27031Orientation.signs box27031_4_gram75_right 0 0 0 7 (158702531986860) false = box27031_4_gram85_left := by decide +kernel

private def box27031_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram75_right 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram85_right : Option (Grid 12) := box27031_4_gram85_rightRows.map Grid.ofRows
private theorem box27031_4_gram85_right_eq : splitChild? row27031Orientation.signs box27031_4_gram75_right 0 0 0 7 (158702531986860) true = box27031_4_gram85_right := by decide +kernel

private theorem box27031_4_gram86_run : box27031_4_gram85_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram85_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram85_left

private def box27031_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram85_left 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram86_left : Option (Grid 12) := box27031_4_gram86_leftRows.map Grid.ofRows
private theorem box27031_4_gram86_left_eq : splitChild? row27031Orientation.signs box27031_4_gram85_left 0 0 4 7 (-158702531986861) false = box27031_4_gram86_left := by decide +kernel

private def box27031_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram85_left 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram86_right : Option (Grid 12) := box27031_4_gram86_rightRows.map Grid.ofRows
private theorem box27031_4_gram86_right_eq : splitChild? row27031Orientation.signs box27031_4_gram85_left 0 0 4 7 (-158702531986861) true = box27031_4_gram86_right := by decide +kernel

private def box27031_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_4_gram87_run0 : Option (Grid 12) := box27031_4_gram87_run0Rows.map Grid.ofRows
private theorem box27031_4_gram87_run0_eq : (box27031_4_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_4_gram87_run0 := by decide +kernel

private theorem box27031_4_gram87_run : box27031_4_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_4_gram87_run0 :=
  box27031_4_gram87_run0_eq

private def box27031_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram87_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram87_left : Option (Grid 12) := box27031_4_gram87_leftRows.map Grid.ofRows
private theorem box27031_4_gram87_left_eq : splitChild? row27031Orientation.signs box27031_4_gram87_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram87_left := by decide +kernel

private def box27031_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram87_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram87_right : Option (Grid 12) := box27031_4_gram87_rightRows.map Grid.ofRows
private theorem box27031_4_gram87_right_eq : splitChild? row27031Orientation.signs box27031_4_gram87_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram87_right := by decide +kernel

private def box27031_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram87_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_4_gram88_run0 : Option (Grid 12) := box27031_4_gram88_run0Rows.map Grid.ofRows
private theorem box27031_4_gram88_run0_eq : (box27031_4_gram87_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340)) = box27031_4_gram88_run0 := by decide +kernel

private theorem box27031_4_gram88_run : box27031_4_gram87_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340) = box27031_4_gram88_run0 :=
  box27031_4_gram88_run0_eq

private def box27031_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram88_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram88_left : Option (Grid 12) := box27031_4_gram88_leftRows.map Grid.ofRows
private theorem box27031_4_gram88_left_eq : splitChild? row27031Orientation.signs box27031_4_gram88_run0 0 0 0 7 (135236266643701) false = box27031_4_gram88_left := by decide +kernel

private def box27031_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram88_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram88_right : Option (Grid 12) := box27031_4_gram88_rightRows.map Grid.ofRows
private theorem box27031_4_gram88_right_eq : splitChild? row27031Orientation.signs box27031_4_gram88_run0 0 0 0 7 (135236266643701) true = box27031_4_gram88_right := by decide +kernel

private def box27031_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram88_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a270))).map Grid.toRows)
private def box27031_4_gram89_run0 : Option (Grid 12) := box27031_4_gram89_run0Rows.map Grid.ofRows
private theorem box27031_4_gram89_run0_eq : (box27031_4_gram88_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a270)) = box27031_4_gram89_run0 := by decide +kernel

private theorem box27031_4_gram89_run : box27031_4_gram88_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a270) = box27031_4_gram89_run0 :=
  box27031_4_gram89_run0_eq

def box27031_4_gram89 : Tree 12 := .close 20 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a270
private theorem box27031_4_gram89_checked : box27031_4_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram89_run (by decide +kernel)

private def box27031_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram88_right.bind (run row27031Orientation.signs 17 0x2140213042104297214392a13240a1204297917492a1a971423132a021a0a2707140))).map Grid.toRows)
private def box27031_4_gram90_run0 : Option (Grid 12) := box27031_4_gram90_run0Rows.map Grid.ofRows
private theorem box27031_4_gram90_run0_eq : (box27031_4_gram88_right.bind (run row27031Orientation.signs 17 0x2140213042104297214392a13240a1204297917492a1a971423132a021a0a2707140)) = box27031_4_gram90_run0 := by decide +kernel

private theorem box27031_4_gram90_run : box27031_4_gram88_right.bind (run row27031Orientation.signs 17 0x2140213042104297214392a13240a1204297917492a1a971423132a021a0a2707140) = box27031_4_gram90_run0 :=
  box27031_4_gram90_run0_eq

def box27031_4_gram90 : Tree 12 := .close 17 0x2140213042104297214392a13240a1204297917492a1a971423132a021a0a2707140
private theorem box27031_4_gram90_checked : box27031_4_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram90_run (by decide +kernel)

def box27031_4_gram88 : Tree 12 := .split 7 0x4297213032a0a130a320a270a340 0 7 (135236266643701) box27031_4_gram89 box27031_4_gram90
private theorem box27031_4_gram88_checked : box27031_4_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram88_run box27031_4_gram88_left_eq box27031_4_gram88_right_eq box27031_4_gram89_checked box27031_4_gram90_checked

private def box27031_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram87_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_4_gram91_run0 : Option (Grid 12) := box27031_4_gram91_run0Rows.map Grid.ofRows
private theorem box27031_4_gram91_run0_eq : (box27031_4_gram87_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_4_gram91_run0 := by decide +kernel

private theorem box27031_4_gram91_run : box27031_4_gram87_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_4_gram91_run0 :=
  box27031_4_gram91_run0_eq

private def box27031_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram91_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram91_left : Option (Grid 12) := box27031_4_gram91_leftRows.map Grid.ofRows
private theorem box27031_4_gram91_left_eq : splitChild? row27031Orientation.signs box27031_4_gram91_run0 0 0 0 7 (135236266643701) false = box27031_4_gram91_left := by decide +kernel

private def box27031_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram91_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram91_right : Option (Grid 12) := box27031_4_gram91_rightRows.map Grid.ofRows
private theorem box27031_4_gram91_right_eq : splitChild? row27031Orientation.signs box27031_4_gram91_run0 0 0 0 7 (135236266643701) true = box27031_4_gram91_right := by decide +kernel

private def box27031_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram91_left.bind (run row27031Orientation.signs 31 0x3194937292a1a97121307320712032102140213042104297214392a132402130421021433240429792a142312130a97132a0a130a32042979174a2707140))).map Grid.toRows)
private def box27031_4_gram92_run0 : Option (Grid 12) := box27031_4_gram92_run0Rows.map Grid.ofRows
private theorem box27031_4_gram92_run0_eq : (box27031_4_gram91_left.bind (run row27031Orientation.signs 31 0x3194937292a1a97121307320712032102140213042104297214392a132402130421021433240429792a142312130a97132a0a130a32042979174a2707140)) = box27031_4_gram92_run0 := by decide +kernel

private theorem box27031_4_gram92_run : box27031_4_gram91_left.bind (run row27031Orientation.signs 31 0x3194937292a1a97121307320712032102140213042104297214392a132402130421021433240429792a142312130a97132a0a130a32042979174a2707140) = box27031_4_gram92_run0 :=
  box27031_4_gram92_run0_eq

def box27031_4_gram92 : Tree 12 := .close 31 0x3194937292a1a97121307320712032102140213042104297214392a132402130421021433240429792a142312130a97132a0a130a32042979174a2707140
private theorem box27031_4_gram92_checked : box27031_4_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram92_run (by decide +kernel)

private def box27031_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram91_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_4_gram93_run0 : Option (Grid 12) := box27031_4_gram93_run0Rows.map Grid.ofRows
private theorem box27031_4_gram93_run0_eq : (box27031_4_gram91_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140)) = box27031_4_gram93_run0 := by decide +kernel

private theorem box27031_4_gram93_run : box27031_4_gram91_right.bind (run row27031Orientation.signs 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140) = box27031_4_gram93_run0 :=
  box27031_4_gram93_run0_eq

def box27031_4_gram93 : Tree 12 := .close 16 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a2707140
private theorem box27031_4_gram93_checked : box27031_4_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram93_run (by decide +kernel)

def box27031_4_gram91 : Tree 12 := .split 1 0xa340 0 7 (135236266643701) box27031_4_gram92 box27031_4_gram93
private theorem box27031_4_gram91_checked : box27031_4_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram91_run box27031_4_gram91_left_eq box27031_4_gram91_right_eq box27031_4_gram92_checked box27031_4_gram93_checked

def box27031_4_gram87 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-134385244250003) box27031_4_gram88 box27031_4_gram91
private theorem box27031_4_gram87_checked : box27031_4_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram87_run box27031_4_gram87_left_eq box27031_4_gram87_right_eq box27031_4_gram88_checked box27031_4_gram91_checked

private theorem box27031_4_gram94_run : box27031_4_gram86_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram86_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram86_right

private def box27031_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram86_right 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram94_left : Option (Grid 12) := box27031_4_gram94_leftRows.map Grid.ofRows
private theorem box27031_4_gram94_left_eq : splitChild? row27031Orientation.signs box27031_4_gram86_right 0 0 0 10 (-134385244250003) false = box27031_4_gram94_left := by decide +kernel

private def box27031_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram86_right 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram94_right : Option (Grid 12) := box27031_4_gram94_rightRows.map Grid.ofRows
private theorem box27031_4_gram94_right_eq : splitChild? row27031Orientation.signs box27031_4_gram86_right 0 0 0 10 (-134385244250003) true = box27031_4_gram94_right := by decide +kernel

private def box27031_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_4_gram95_run0 : Option (Grid 12) := box27031_4_gram95_run0Rows.map Grid.ofRows
private theorem box27031_4_gram95_run0_eq : (box27031_4_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_4_gram95_run0 := by decide +kernel

private theorem box27031_4_gram95_run : box27031_4_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_4_gram95_run0 :=
  box27031_4_gram95_run0_eq

private def box27031_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram95_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram95_left : Option (Grid 12) := box27031_4_gram95_leftRows.map Grid.ofRows
private theorem box27031_4_gram95_left_eq : splitChild? row27031Orientation.signs box27031_4_gram95_run0 0 0 0 7 (135236266643701) false = box27031_4_gram95_left := by decide +kernel

private def box27031_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram95_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram95_right : Option (Grid 12) := box27031_4_gram95_rightRows.map Grid.ofRows
private theorem box27031_4_gram95_right_eq : splitChild? row27031Orientation.signs box27031_4_gram95_run0 0 0 0 7 (135236266643701) true = box27031_4_gram95_right := by decide +kernel

private def box27031_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_4_gram96_run0 : Option (Grid 12) := box27031_4_gram96_run0Rows.map Grid.ofRows
private theorem box27031_4_gram96_run0_eq : (box27031_4_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_4_gram96_run0 := by decide +kernel

private theorem box27031_4_gram96_run : box27031_4_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_4_gram96_run0 :=
  box27031_4_gram96_run0_eq

def box27031_4_gram96 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_4_gram96_checked : box27031_4_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram96_run (by decide +kernel)

private def box27031_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram95_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_4_gram97_run0 : Option (Grid 12) := box27031_4_gram97_run0Rows.map Grid.ofRows
private theorem box27031_4_gram97_run0_eq : (box27031_4_gram95_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320)) = box27031_4_gram97_run0 := by decide +kernel

private theorem box27031_4_gram97_run : box27031_4_gram95_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320) = box27031_4_gram97_run0 :=
  box27031_4_gram97_run0_eq

def box27031_4_gram97 : Tree 12 := .close 13 0xa094907292a1a971a430a1309174a370a2707340714071307320
private theorem box27031_4_gram97_checked : box27031_4_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram97_run (by decide +kernel)

def box27031_4_gram95 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (135236266643701) box27031_4_gram96 box27031_4_gram97
private theorem box27031_4_gram95_checked : box27031_4_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram95_run box27031_4_gram95_left_eq box27031_4_gram95_right_eq box27031_4_gram96_checked box27031_4_gram97_checked

private def box27031_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310))).map Grid.toRows)
private def box27031_4_gram98_run0 : Option (Grid 12) := box27031_4_gram98_run0Rows.map Grid.ofRows
private theorem box27031_4_gram98_run0_eq : (box27031_4_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310)) = box27031_4_gram98_run0 := by decide +kernel

private theorem box27031_4_gram98_run : box27031_4_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310) = box27031_4_gram98_run0 :=
  box27031_4_gram98_run0_eq

private def box27031_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram98_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27031_4_gram98_left : Option (Grid 12) := box27031_4_gram98_leftRows.map Grid.ofRows
private theorem box27031_4_gram98_left_eq : splitChild? row27031Orientation.signs box27031_4_gram98_run0 0 0 0 7 (135236266643701) false = box27031_4_gram98_left := by decide +kernel

private def box27031_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram98_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27031_4_gram98_right : Option (Grid 12) := box27031_4_gram98_rightRows.map Grid.ofRows
private theorem box27031_4_gram98_right_eq : splitChild? row27031Orientation.signs box27031_4_gram98_run0 0 0 0 7 (135236266643701) true = box27031_4_gram98_right := by decide +kernel

private def box27031_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram98_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130))).map Grid.toRows)
private def box27031_4_gram99_run0 : Option (Grid 12) := box27031_4_gram99_run0Rows.map Grid.ofRows
private theorem box27031_4_gram99_run0_eq : (box27031_4_gram98_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130)) = box27031_4_gram99_run0 := by decide +kernel

private theorem box27031_4_gram99_run : box27031_4_gram98_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130) = box27031_4_gram99_run0 :=
  box27031_4_gram99_run0_eq

def box27031_4_gram99 : Tree 12 := .close 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130
private theorem box27031_4_gram99_checked : box27031_4_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram99_run (by decide +kernel)

private def box27031_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram98_right.bind (run row27031Orientation.signs 19 0xa0949074907292a1a971a4707140a430a130713021309174a370a27032707340714071307320))).map Grid.toRows)
private def box27031_4_gram100_run0 : Option (Grid 12) := box27031_4_gram100_run0Rows.map Grid.ofRows
private theorem box27031_4_gram100_run0_eq : (box27031_4_gram98_right.bind (run row27031Orientation.signs 19 0xa0949074907292a1a971a4707140a430a130713021309174a370a27032707340714071307320)) = box27031_4_gram100_run0 := by decide +kernel

private theorem box27031_4_gram100_run : box27031_4_gram98_right.bind (run row27031Orientation.signs 19 0xa0949074907292a1a971a4707140a430a130713021309174a370a27032707340714071307320) = box27031_4_gram100_run0 :=
  box27031_4_gram100_run0_eq

def box27031_4_gram100 : Tree 12 := .close 19 0xa0949074907292a1a971a4707140a430a130713021309174a370a27032707340714071307320
private theorem box27031_4_gram100_checked : box27031_4_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram100_run (by decide +kernel)

def box27031_4_gram98 : Tree 12 := .split 8 0x42312130423073a032a0a270a410a310 0 7 (135236266643701) box27031_4_gram99 box27031_4_gram100
private theorem box27031_4_gram98_checked : box27031_4_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram98_run box27031_4_gram98_left_eq box27031_4_gram98_right_eq box27031_4_gram99_checked box27031_4_gram100_checked

def box27031_4_gram94 : Tree 12 := .split 0 0x0 0 10 (-134385244250003) box27031_4_gram95 box27031_4_gram98
private theorem box27031_4_gram94_checked : box27031_4_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram86_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram94_run box27031_4_gram94_left_eq box27031_4_gram94_right_eq box27031_4_gram95_checked box27031_4_gram98_checked

def box27031_4_gram86 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box27031_4_gram87 box27031_4_gram94
private theorem box27031_4_gram86_checked : box27031_4_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram86_run box27031_4_gram86_left_eq box27031_4_gram86_right_eq box27031_4_gram87_checked box27031_4_gram94_checked

private def box27031_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram85_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_4_gram101_run0 : Option (Grid 12) := box27031_4_gram101_run0Rows.map Grid.ofRows
private theorem box27031_4_gram101_run0_eq : (box27031_4_gram85_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram101_run0 := by decide +kernel

private theorem box27031_4_gram101_run : box27031_4_gram85_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram101_run0 :=
  box27031_4_gram101_run0_eq

private def box27031_4_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram101_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram101_left : Option (Grid 12) := box27031_4_gram101_leftRows.map Grid.ofRows
private theorem box27031_4_gram101_left_eq : splitChild? row27031Orientation.signs box27031_4_gram101_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram101_left := by decide +kernel

private def box27031_4_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram101_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram101_right : Option (Grid 12) := box27031_4_gram101_rightRows.map Grid.ofRows
private theorem box27031_4_gram101_right_eq : splitChild? row27031Orientation.signs box27031_4_gram101_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram101_right := by decide +kernel

private def box27031_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram101_left.bind (run row27031Orientation.signs 31 0x429791747032a2703270703232707340713070323270734070323270734070323270734070323270734070323270734070323270a4977194703232707340))).map Grid.toRows)
private def box27031_4_gram102_run0 : Option (Grid 12) := box27031_4_gram102_run0Rows.map Grid.ofRows
private theorem box27031_4_gram102_run0_eq : (box27031_4_gram101_left.bind (run row27031Orientation.signs 31 0x429791747032a2703270703232707340713070323270734070323270734070323270734070323270734070323270734070323270a4977194703232707340)) = box27031_4_gram102_run0 := by decide +kernel

private theorem box27031_4_gram102_run : box27031_4_gram101_left.bind (run row27031Orientation.signs 31 0x429791747032a2703270703232707340713070323270734070323270734070323270734070323270734070323270734070323270a4977194703232707340) = box27031_4_gram102_run0 :=
  box27031_4_gram102_run0_eq

private def box27031_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram102_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram102_left : Option (Grid 12) := box27031_4_gram102_leftRows.map Grid.ofRows
private theorem box27031_4_gram102_left_eq : splitChild? row27031Orientation.signs box27031_4_gram102_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram102_left := by decide +kernel

private def box27031_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram102_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram102_right : Option (Grid 12) := box27031_4_gram102_rightRows.map Grid.ofRows
private theorem box27031_4_gram102_right_eq : splitChild? row27031Orientation.signs box27031_4_gram102_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram102_right := by decide +kernel

private def box27031_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram102_left.bind (run row27031Orientation.signs 16 0x21402130421032104297219791a492a1a971423132a0a340a430a1302130a320))).map Grid.toRows)
private def box27031_4_gram103_run0 : Option (Grid 12) := box27031_4_gram103_run0Rows.map Grid.ofRows
private theorem box27031_4_gram103_run0_eq : (box27031_4_gram102_left.bind (run row27031Orientation.signs 16 0x21402130421032104297219791a492a1a971423132a0a340a430a1302130a320)) = box27031_4_gram103_run0 := by decide +kernel

private theorem box27031_4_gram103_run : box27031_4_gram102_left.bind (run row27031Orientation.signs 16 0x21402130421032104297219791a492a1a971423132a0a340a430a1302130a320) = box27031_4_gram103_run0 :=
  box27031_4_gram103_run0_eq

def box27031_4_gram103 : Tree 12 := .close 16 0x21402130421032104297219791a492a1a971423132a0a340a430a1302130a320
private theorem box27031_4_gram103_checked : box27031_4_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram103_run (by decide +kernel)

private def box27031_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram102_right.bind (run row27031Orientation.signs 22 0x214042104297214392a1a97142313240a1302130a320429792a1a971423132a0a270a340a13071302130a320))).map Grid.toRows)
private def box27031_4_gram104_run0 : Option (Grid 12) := box27031_4_gram104_run0Rows.map Grid.ofRows
private theorem box27031_4_gram104_run0_eq : (box27031_4_gram102_right.bind (run row27031Orientation.signs 22 0x214042104297214392a1a97142313240a1302130a320429792a1a971423132a0a270a340a13071302130a320)) = box27031_4_gram104_run0 := by decide +kernel

private theorem box27031_4_gram104_run : box27031_4_gram102_right.bind (run row27031Orientation.signs 22 0x214042104297214392a1a97142313240a1302130a320429792a1a971423132a0a270a340a13071302130a320) = box27031_4_gram104_run0 :=
  box27031_4_gram104_run0_eq

def box27031_4_gram104 : Tree 12 := .close 22 0x214042104297214392a1a97142313240a1302130a320429792a1a971423132a0a270a340a13071302130a320
private theorem box27031_4_gram104_checked : box27031_4_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram104_run (by decide +kernel)

def box27031_4_gram102 : Tree 12 := .split 31 0x429791747032a2703270703232707340713070323270734070323270734070323270734070323270734070323270734070323270a4977194703232707340 0 10 (-134385244250003) box27031_4_gram103 box27031_4_gram104
private theorem box27031_4_gram102_checked : box27031_4_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram101_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram102_run box27031_4_gram102_left_eq box27031_4_gram102_right_eq box27031_4_gram103_checked box27031_4_gram104_checked

private def box27031_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram101_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_4_gram105_run0 : Option (Grid 12) := box27031_4_gram105_run0Rows.map Grid.ofRows
private theorem box27031_4_gram105_run0_eq : (box27031_4_gram101_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_4_gram105_run0 := by decide +kernel

private theorem box27031_4_gram105_run : box27031_4_gram101_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_4_gram105_run0 :=
  box27031_4_gram105_run0_eq

private def box27031_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram105_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram105_left : Option (Grid 12) := box27031_4_gram105_leftRows.map Grid.ofRows
private theorem box27031_4_gram105_left_eq : splitChild? row27031Orientation.signs box27031_4_gram105_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram105_left := by decide +kernel

private def box27031_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram105_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram105_right : Option (Grid 12) := box27031_4_gram105_rightRows.map Grid.ofRows
private theorem box27031_4_gram105_right_eq : splitChild? row27031Orientation.signs box27031_4_gram105_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram105_right := by decide +kernel

private def box27031_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram105_left.bind (run row27031Orientation.signs 29 0x4210429792a1214021304210321021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_4_gram106_run0 : Option (Grid 12) := box27031_4_gram106_run0Rows.map Grid.ofRows
private theorem box27031_4_gram106_run0_eq : (box27031_4_gram105_left.bind (run row27031Orientation.signs 29 0x4210429792a1214021304210321021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_4_gram106_run0 := by decide +kernel

private theorem box27031_4_gram106_run : box27031_4_gram105_left.bind (run row27031Orientation.signs 29 0x4210429792a1214021304210321021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_4_gram106_run0 :=
  box27031_4_gram106_run0_eq

def box27031_4_gram106 : Tree 12 := .close 29 0x4210429792a1214021304210321021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_4_gram106_checked : box27031_4_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram105_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram106_run (by decide +kernel)

private def box27031_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram105_right.bind (run row27031Orientation.signs 7 0x213032a04230a32032a0a270a310))).map Grid.toRows)
private def box27031_4_gram107_run0 : Option (Grid 12) := box27031_4_gram107_run0Rows.map Grid.ofRows
private theorem box27031_4_gram107_run0_eq : (box27031_4_gram105_right.bind (run row27031Orientation.signs 7 0x213032a04230a32032a0a270a310)) = box27031_4_gram107_run0 := by decide +kernel

private theorem box27031_4_gram107_run : box27031_4_gram105_right.bind (run row27031Orientation.signs 7 0x213032a04230a32032a0a270a310) = box27031_4_gram107_run0 :=
  box27031_4_gram107_run0_eq

private def box27031_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram107_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram107_left : Option (Grid 12) := box27031_4_gram107_leftRows.map Grid.ofRows
private theorem box27031_4_gram107_left_eq : splitChild? row27031Orientation.signs box27031_4_gram107_run0 0 0 0 7 (182168797330018) false = box27031_4_gram107_left := by decide +kernel

private def box27031_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram107_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram107_right : Option (Grid 12) := box27031_4_gram107_rightRows.map Grid.ofRows
private theorem box27031_4_gram107_right_eq : splitChild? row27031Orientation.signs box27031_4_gram107_run0 0 0 0 7 (182168797330018) true = box27031_4_gram107_right := by decide +kernel

private def box27031_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram107_left.bind (run row27031Orientation.signs 32 0x71949172713292a1a9713240714021402130742071204210321042979174214392a1a971324071407420429792a1a9712130917432a04270a1307130a320423132a021a0a370a27073407140))).map Grid.toRows)
private def box27031_4_gram108_run0 : Option (Grid 12) := box27031_4_gram108_run0Rows.map Grid.ofRows
private theorem box27031_4_gram108_run0_eq : (box27031_4_gram107_left.bind (run row27031Orientation.signs 32 0x71949172713292a1a9713240714021402130742071204210321042979174214392a1a971324071407420429792a1a9712130917432a04270a1307130a320423132a021a0a370a27073407140)) = box27031_4_gram108_run0 := by decide +kernel

private def box27031_4_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram108_run0.bind (run row27031Orientation.signs 6 0x71949172713292a1a9713240))).map Grid.toRows)
private def box27031_4_gram108_run32 : Option (Grid 12) := box27031_4_gram108_run32Rows.map Grid.ofRows
private theorem box27031_4_gram108_run32_eq : (box27031_4_gram108_run0.bind (run row27031Orientation.signs 6 0x71949172713292a1a9713240)) = box27031_4_gram108_run32 := by decide +kernel

private theorem box27031_4_gram108_run : box27031_4_gram107_left.bind (run row27031Orientation.signs 38 0x71949172713292a1a9713240714021402130742071204210321042979174214392a1a971324071407420429792a1a9712130917432a04270a1307130a320423132a021a0a370a27073407140) = box27031_4_gram108_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x71949172713292a1a9713240714021402130742071204210321042979174214392a1a971324071407420429792a1a9712130917432a04270a1307130a320423132a021a0a370a27073407140 box27031_4_gram108_run0_eq (box27031_4_gram108_run32_eq)

def box27031_4_gram108 : Tree 12 := .close 38 0x71949172713292a1a9713240714021402130742071204210321042979174214392a1a971324071407420429792a1a9712130917432a04270a1307130a320423132a021a0a370a27073407140
private theorem box27031_4_gram108_checked : box27031_4_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram108_run (by decide +kernel)

private def box27031_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram107_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a130a3209174a27071307320))).map Grid.toRows)
private def box27031_4_gram109_run0 : Option (Grid 12) := box27031_4_gram109_run0Rows.map Grid.ofRows
private theorem box27031_4_gram109_run0_eq : (box27031_4_gram107_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a130a3209174a27071307320)) = box27031_4_gram109_run0 := by decide +kernel

private theorem box27031_4_gram109_run : box27031_4_gram107_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a130a3209174a27071307320) = box27031_4_gram109_run0 :=
  box27031_4_gram109_run0_eq

def box27031_4_gram109 : Tree 12 := .close 14 0x432121402130429792a1a971423132a0a130a3209174a27071307320
private theorem box27031_4_gram109_checked : box27031_4_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram107_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram109_run (by decide +kernel)

def box27031_4_gram107 : Tree 12 := .split 7 0x213032a04230a32032a0a270a310 0 7 (182168797330018) box27031_4_gram108 box27031_4_gram109
private theorem box27031_4_gram107_checked : box27031_4_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram105_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram107_run box27031_4_gram107_left_eq box27031_4_gram107_right_eq box27031_4_gram108_checked box27031_4_gram109_checked

def box27031_4_gram105 : Tree 12 := .split 2 0x91747140 0 10 (-134385244250003) box27031_4_gram106 box27031_4_gram107
private theorem box27031_4_gram105_checked : box27031_4_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram101_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram105_run box27031_4_gram105_left_eq box27031_4_gram105_right_eq box27031_4_gram106_checked box27031_4_gram107_checked

def box27031_4_gram101 : Tree 12 := .split 1 0x7320 4 7 (-158702531986861) box27031_4_gram102 box27031_4_gram105
private theorem box27031_4_gram101_checked : box27031_4_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram101_run box27031_4_gram101_left_eq box27031_4_gram101_right_eq box27031_4_gram102_checked box27031_4_gram105_checked

def box27031_4_gram85 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box27031_4_gram86 box27031_4_gram101
private theorem box27031_4_gram85_checked : box27031_4_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram85_run box27031_4_gram85_left_eq box27031_4_gram85_right_eq box27031_4_gram86_checked box27031_4_gram101_checked

def box27031_4_gram75 : Tree 12 := .split 1 0x7194 0 10 (-158135183724394) box27031_4_gram76 box27031_4_gram85
private theorem box27031_4_gram75_checked : box27031_4_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram75_run box27031_4_gram75_left_eq box27031_4_gram75_right_eq box27031_4_gram76_checked box27031_4_gram85_checked

private theorem box27031_4_gram110_run : box27031_4_gram74_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram74_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram74_right

private def box27031_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram74_right 0 0 0 10 (-158135183724394) false).map Grid.toRows)
private def box27031_4_gram110_left : Option (Grid 12) := box27031_4_gram110_leftRows.map Grid.ofRows
private theorem box27031_4_gram110_left_eq : splitChild? row27031Orientation.signs box27031_4_gram74_right 0 0 0 10 (-158135183724394) false = box27031_4_gram110_left := by decide +kernel

private def box27031_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram74_right 0 0 0 10 (-158135183724394) true).map Grid.toRows)
private def box27031_4_gram110_right : Option (Grid 12) := box27031_4_gram110_rightRows.map Grid.ofRows
private theorem box27031_4_gram110_right_eq : splitChild? row27031Orientation.signs box27031_4_gram74_right 0 0 0 10 (-158135183724394) true = box27031_4_gram110_right := by decide +kernel

private def box27031_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_4_gram111_run0 : Option (Grid 12) := box27031_4_gram111_run0Rows.map Grid.ofRows
private theorem box27031_4_gram111_run0_eq : (box27031_4_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_4_gram111_run0 := by decide +kernel

private theorem box27031_4_gram111_run : box27031_4_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_4_gram111_run0 :=
  box27031_4_gram111_run0_eq

private def box27031_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram111_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram111_left : Option (Grid 12) := box27031_4_gram111_leftRows.map Grid.ofRows
private theorem box27031_4_gram111_left_eq : splitChild? row27031Orientation.signs box27031_4_gram111_run0 0 0 0 7 (158702531986860) false = box27031_4_gram111_left := by decide +kernel

private def box27031_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram111_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram111_right : Option (Grid 12) := box27031_4_gram111_rightRows.map Grid.ofRows
private theorem box27031_4_gram111_right_eq : splitChild? row27031Orientation.signs box27031_4_gram111_run0 0 0 0 7 (158702531986860) true = box27031_4_gram111_right := by decide +kernel

private def box27031_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram111_left.bind (run row27031Orientation.signs 8 0xa230541050a1a341a431a130a320a270))).map Grid.toRows)
private def box27031_4_gram112_run0 : Option (Grid 12) := box27031_4_gram112_run0Rows.map Grid.ofRows
private theorem box27031_4_gram112_run0_eq : (box27031_4_gram111_left.bind (run row27031Orientation.signs 8 0xa230541050a1a341a431a130a320a270)) = box27031_4_gram112_run0 := by decide +kernel

private theorem box27031_4_gram112_run : box27031_4_gram111_left.bind (run row27031Orientation.signs 8 0xa230541050a1a341a431a130a320a270) = box27031_4_gram112_run0 :=
  box27031_4_gram112_run0_eq

private def box27031_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram112_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram112_left : Option (Grid 12) := box27031_4_gram112_leftRows.map Grid.ofRows
private theorem box27031_4_gram112_left_eq : splitChild? row27031Orientation.signs box27031_4_gram112_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram112_left := by decide +kernel

private def box27031_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram112_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram112_right : Option (Grid 12) := box27031_4_gram112_rightRows.map Grid.ofRows
private theorem box27031_4_gram112_right_eq : splitChild? row27031Orientation.signs box27031_4_gram112_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram112_right := by decide +kernel

private def box27031_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram112_left.bind (run row27031Orientation.signs 14 0x4321325032402140423052a742703250a23052a742a7a341a4707540))).map Grid.toRows)
private def box27031_4_gram113_run0 : Option (Grid 12) := box27031_4_gram113_run0Rows.map Grid.ofRows
private theorem box27031_4_gram113_run0_eq : (box27031_4_gram112_left.bind (run row27031Orientation.signs 14 0x4321325032402140423052a742703250a23052a742a7a341a4707540)) = box27031_4_gram113_run0 := by decide +kernel

private theorem box27031_4_gram113_run : box27031_4_gram112_left.bind (run row27031Orientation.signs 14 0x4321325032402140423052a742703250a23052a742a7a341a4707540) = box27031_4_gram113_run0 :=
  box27031_4_gram113_run0_eq

def box27031_4_gram113 : Tree 12 := .close 14 0x4321325032402140423052a742703250a23052a742a7a341a4707540
private theorem box27031_4_gram113_checked : box27031_4_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram113_run (by decide +kernel)

private def box27031_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram112_right.bind (run row27031Orientation.signs 4 0xa471714071a57540))).map Grid.toRows)
private def box27031_4_gram114_run0 : Option (Grid 12) := box27031_4_gram114_run0Rows.map Grid.ofRows
private theorem box27031_4_gram114_run0_eq : (box27031_4_gram112_right.bind (run row27031Orientation.signs 4 0xa471714071a57540)) = box27031_4_gram114_run0 := by decide +kernel

private theorem box27031_4_gram114_run : box27031_4_gram112_right.bind (run row27031Orientation.signs 4 0xa471714071a57540) = box27031_4_gram114_run0 :=
  box27031_4_gram114_run0_eq

def box27031_4_gram114 : Tree 12 := .close 4 0xa471714071a57540
private theorem box27031_4_gram114_checked : box27031_4_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram114_run (by decide +kernel)

def box27031_4_gram112 : Tree 12 := .split 8 0xa230541050a1a341a431a130a320a270 4 7 (-64837470614227) box27031_4_gram113 box27031_4_gram114
private theorem box27031_4_gram112_checked : box27031_4_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram112_run box27031_4_gram112_left_eq box27031_4_gram112_right_eq box27031_4_gram113_checked box27031_4_gram114_checked

private def box27031_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram111_right.bind (run row27031Orientation.signs 14 0x3120214332a032402140a230423042a7a341a43132a0a130a320a270))).map Grid.toRows)
private def box27031_4_gram115_run0 : Option (Grid 12) := box27031_4_gram115_run0Rows.map Grid.ofRows
private theorem box27031_4_gram115_run0_eq : (box27031_4_gram111_right.bind (run row27031Orientation.signs 14 0x3120214332a032402140a230423042a7a341a43132a0a130a320a270)) = box27031_4_gram115_run0 := by decide +kernel

private theorem box27031_4_gram115_run : box27031_4_gram111_right.bind (run row27031Orientation.signs 14 0x3120214332a032402140a230423042a7a341a43132a0a130a320a270) = box27031_4_gram115_run0 :=
  box27031_4_gram115_run0_eq

def box27031_4_gram115 : Tree 12 := .close 14 0x3120214332a032402140a230423042a7a341a43132a0a130a320a270
private theorem box27031_4_gram115_checked : box27031_4_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram111_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram115_run (by decide +kernel)

def box27031_4_gram111 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (158702531986860) box27031_4_gram112 box27031_4_gram115
private theorem box27031_4_gram111_checked : box27031_4_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram111_run box27031_4_gram111_left_eq box27031_4_gram111_right_eq box27031_4_gram112_checked box27031_4_gram115_checked

private def box27031_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram110_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_4_gram116_run0 : Option (Grid 12) := box27031_4_gram116_run0Rows.map Grid.ofRows
private theorem box27031_4_gram116_run0_eq : (box27031_4_gram110_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_4_gram116_run0 := by decide +kernel

private theorem box27031_4_gram116_run : box27031_4_gram110_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_4_gram116_run0 :=
  box27031_4_gram116_run0_eq

private def box27031_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram116_run0 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27031_4_gram116_left : Option (Grid 12) := box27031_4_gram116_leftRows.map Grid.ofRows
private theorem box27031_4_gram116_left_eq : splitChild? row27031Orientation.signs box27031_4_gram116_run0 0 0 0 7 (158702531986860) false = box27031_4_gram116_left := by decide +kernel

private def box27031_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram116_run0 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27031_4_gram116_right : Option (Grid 12) := box27031_4_gram116_rightRows.map Grid.ofRows
private theorem box27031_4_gram116_right_eq : splitChild? row27031Orientation.signs box27031_4_gram116_run0 0 0 0 7 (158702531986860) true = box27031_4_gram116_right := by decide +kernel

private def box27031_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram116_left.bind (run row27031Orientation.signs 6 0x71204230213073a032a0a270))).map Grid.toRows)
private def box27031_4_gram117_run0 : Option (Grid 12) := box27031_4_gram117_run0Rows.map Grid.ofRows
private theorem box27031_4_gram117_run0_eq : (box27031_4_gram116_left.bind (run row27031Orientation.signs 6 0x71204230213073a032a0a270)) = box27031_4_gram117_run0 := by decide +kernel

private theorem box27031_4_gram117_run : box27031_4_gram116_left.bind (run row27031Orientation.signs 6 0x71204230213073a032a0a270) = box27031_4_gram117_run0 :=
  box27031_4_gram117_run0_eq

private def box27031_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram117_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram117_left : Option (Grid 12) := box27031_4_gram117_leftRows.map Grid.ofRows
private theorem box27031_4_gram117_left_eq : splitChild? row27031Orientation.signs box27031_4_gram117_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram117_left := by decide +kernel

private def box27031_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram117_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram117_right : Option (Grid 12) := box27031_4_gram117_rightRows.map Grid.ofRows
private theorem box27031_4_gram117_right_eq : splitChild? row27031Orientation.signs box27031_4_gram117_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram117_right := by decide +kernel

private theorem box27031_4_gram118_run : box27031_4_gram117_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram117_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram117_left

private def box27031_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram117_left 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram118_left : Option (Grid 12) := box27031_4_gram118_leftRows.map Grid.ofRows
private theorem box27031_4_gram118_left_eq : splitChild? row27031Orientation.signs box27031_4_gram117_left 0 0 0 10 (-134385244250003) false = box27031_4_gram118_left := by decide +kernel

private def box27031_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram117_left 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram118_right : Option (Grid 12) := box27031_4_gram118_rightRows.map Grid.ofRows
private theorem box27031_4_gram118_right_eq : splitChild? row27031Orientation.signs box27031_4_gram117_left 0 0 0 10 (-134385244250003) true = box27031_4_gram118_right := by decide +kernel

private def box27031_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram118_left.bind (run row27031Orientation.signs 10 0x7042423132a0a3404230213042a732a0a470a320))).map Grid.toRows)
private def box27031_4_gram119_run0 : Option (Grid 12) := box27031_4_gram119_run0Rows.map Grid.ofRows
private theorem box27031_4_gram119_run0_eq : (box27031_4_gram118_left.bind (run row27031Orientation.signs 10 0x7042423132a0a3404230213042a732a0a470a320)) = box27031_4_gram119_run0 := by decide +kernel

private theorem box27031_4_gram119_run : box27031_4_gram118_left.bind (run row27031Orientation.signs 10 0x7042423132a0a3404230213042a732a0a470a320) = box27031_4_gram119_run0 :=
  box27031_4_gram119_run0_eq

def box27031_4_gram119 : Tree 12 := .close 10 0x7042423132a0a3404230213042a732a0a470a320
private theorem box27031_4_gram119_checked : box27031_4_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram119_run (by decide +kernel)

private def box27031_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram118_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310))).map Grid.toRows)
private def box27031_4_gram120_run0 : Option (Grid 12) := box27031_4_gram120_run0Rows.map Grid.ofRows
private theorem box27031_4_gram120_run0_eq : (box27031_4_gram118_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310)) = box27031_4_gram120_run0 := by decide +kernel

private theorem box27031_4_gram120_run : box27031_4_gram118_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310) = box27031_4_gram120_run0 :=
  box27031_4_gram120_run0_eq

def box27031_4_gram120 : Tree 12 := .close 9 0x704242314230213042a732a0a470a410a310
private theorem box27031_4_gram120_checked : box27031_4_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram120_run (by decide +kernel)

def box27031_4_gram118 : Tree 12 := .split 0 0x0 0 10 (-134385244250003) box27031_4_gram119 box27031_4_gram120
private theorem box27031_4_gram118_checked : box27031_4_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram118_run box27031_4_gram118_left_eq box27031_4_gram118_right_eq box27031_4_gram119_checked box27031_4_gram120_checked

private def box27031_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram117_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140))).map Grid.toRows)
private def box27031_4_gram121_run0 : Option (Grid 12) := box27031_4_gram121_run0Rows.map Grid.ofRows
private theorem box27031_4_gram121_run0_eq : (box27031_4_gram117_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140)) = box27031_4_gram121_run0 := by decide +kernel

private theorem box27031_4_gram121_run : box27031_4_gram117_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140) = box27031_4_gram121_run0 :=
  box27031_4_gram121_run0_eq

def box27031_4_gram121 : Tree 12 := .close 10 0x743173a0a34071407130742042a77341a4707140
private theorem box27031_4_gram121_checked : box27031_4_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram121_run (by decide +kernel)

def box27031_4_gram117 : Tree 12 := .split 6 0x71204230213073a032a0a270 4 7 (-64837470614227) box27031_4_gram118 box27031_4_gram121
private theorem box27031_4_gram117_checked : box27031_4_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram117_run box27031_4_gram117_left_eq box27031_4_gram117_right_eq box27031_4_gram118_checked box27031_4_gram121_checked

private def box27031_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram116_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_4_gram122_run0 : Option (Grid 12) := box27031_4_gram122_run0Rows.map Grid.ofRows
private theorem box27031_4_gram122_run0_eq : (box27031_4_gram116_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_4_gram122_run0 := by decide +kernel

private theorem box27031_4_gram122_run : box27031_4_gram116_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_4_gram122_run0 :=
  box27031_4_gram122_run0_eq

private def box27031_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram122_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram122_left : Option (Grid 12) := box27031_4_gram122_leftRows.map Grid.ofRows
private theorem box27031_4_gram122_left_eq : splitChild? row27031Orientation.signs box27031_4_gram122_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram122_left := by decide +kernel

private def box27031_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram122_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram122_right : Option (Grid 12) := box27031_4_gram122_rightRows.map Grid.ofRows
private theorem box27031_4_gram122_right_eq : splitChild? row27031Orientation.signs box27031_4_gram122_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram122_right := by decide +kernel

private theorem box27031_4_gram123_run : box27031_4_gram122_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram122_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram122_left

private def box27031_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram122_left 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram123_left : Option (Grid 12) := box27031_4_gram123_leftRows.map Grid.ofRows
private theorem box27031_4_gram123_left_eq : splitChild? row27031Orientation.signs box27031_4_gram122_left 0 0 0 10 (-134385244250003) false = box27031_4_gram123_left := by decide +kernel

private def box27031_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram122_left 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram123_right : Option (Grid 12) := box27031_4_gram123_rightRows.map Grid.ofRows
private theorem box27031_4_gram123_right_eq : splitChild? row27031Orientation.signs box27031_4_gram122_left 0 0 0 10 (-134385244250003) true = box27031_4_gram123_right := by decide +kernel

private def box27031_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram123_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410))).map Grid.toRows)
private def box27031_4_gram124_run0 : Option (Grid 12) := box27031_4_gram124_run0Rows.map Grid.ofRows
private theorem box27031_4_gram124_run0_eq : (box27031_4_gram123_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410)) = box27031_4_gram124_run0 := by decide +kernel

private theorem box27031_4_gram124_run : box27031_4_gram123_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410) = box27031_4_gram124_run0 :=
  box27031_4_gram124_run0_eq

private def box27031_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram124_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram124_left : Option (Grid 12) := box27031_4_gram124_leftRows.map Grid.ofRows
private theorem box27031_4_gram124_left_eq : splitChild? row27031Orientation.signs box27031_4_gram124_run0 0 0 0 7 (182168797330018) false = box27031_4_gram124_left := by decide +kernel

private def box27031_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram124_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram124_right : Option (Grid 12) := box27031_4_gram124_rightRows.map Grid.ofRows
private theorem box27031_4_gram124_right_eq : splitChild? row27031Orientation.signs box27031_4_gram124_run0 0 0 0 7 (182168797330018) true = box27031_4_gram124_right := by decide +kernel

private def box27031_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_4_gram125_run0 : Option (Grid 12) := box27031_4_gram125_run0Rows.map Grid.ofRows
private theorem box27031_4_gram125_run0_eq : (box27031_4_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_4_gram125_run0 := by decide +kernel

private theorem box27031_4_gram125_run : box27031_4_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_4_gram125_run0 :=
  box27031_4_gram125_run0_eq

def box27031_4_gram125 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_4_gram125_checked : box27031_4_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram125_run (by decide +kernel)

private def box27031_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram124_right.bind (run row27031Orientation.signs 8 0xa270a230a310a074a471714071307320))).map Grid.toRows)
private def box27031_4_gram126_run0 : Option (Grid 12) := box27031_4_gram126_run0Rows.map Grid.ofRows
private theorem box27031_4_gram126_run0_eq : (box27031_4_gram124_right.bind (run row27031Orientation.signs 8 0xa270a230a310a074a471714071307320)) = box27031_4_gram126_run0 := by decide +kernel

private theorem box27031_4_gram126_run : box27031_4_gram124_right.bind (run row27031Orientation.signs 8 0xa270a230a310a074a471714071307320) = box27031_4_gram126_run0 :=
  box27031_4_gram126_run0_eq

def box27031_4_gram126 : Tree 12 := .close 8 0xa270a230a310a074a471714071307320
private theorem box27031_4_gram126_checked : box27031_4_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram126_run (by decide +kernel)

def box27031_4_gram124 : Tree 12 := .split 5 0xa130a32073a0a270a410 0 7 (182168797330018) box27031_4_gram125 box27031_4_gram126
private theorem box27031_4_gram124_checked : box27031_4_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram124_run box27031_4_gram124_left_eq box27031_4_gram124_right_eq box27031_4_gram125_checked box27031_4_gram126_checked

private def box27031_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram123_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_4_gram127_run0 : Option (Grid 12) := box27031_4_gram127_run0Rows.map Grid.ofRows
private theorem box27031_4_gram127_run0_eq : (box27031_4_gram123_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_4_gram127_run0 := by decide +kernel

private theorem box27031_4_gram127_run : box27031_4_gram123_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_4_gram127_run0 :=
  box27031_4_gram127_run0_eq

private def box27031_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram127_run0 0 0 0 7 (182168797330018) false).map Grid.toRows)
private def box27031_4_gram127_left : Option (Grid 12) := box27031_4_gram127_leftRows.map Grid.ofRows
private theorem box27031_4_gram127_left_eq : splitChild? row27031Orientation.signs box27031_4_gram127_run0 0 0 0 7 (182168797330018) false = box27031_4_gram127_left := by decide +kernel

private def box27031_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram127_run0 0 0 0 7 (182168797330018) true).map Grid.toRows)
private def box27031_4_gram127_right : Option (Grid 12) := box27031_4_gram127_rightRows.map Grid.ofRows
private theorem box27031_4_gram127_right_eq : splitChild? row27031Orientation.signs box27031_4_gram127_run0 0 0 0 7 (182168797330018) true = box27031_4_gram127_right := by decide +kernel

private def box27031_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram127_left.bind (run row27031Orientation.signs 18 0x974292a1a97174a042a071a021a0a470a270a130a4109174a074a471a370734071407130))).map Grid.toRows)
private def box27031_4_gram128_run0 : Option (Grid 12) := box27031_4_gram128_run0Rows.map Grid.ofRows
private theorem box27031_4_gram128_run0_eq : (box27031_4_gram127_left.bind (run row27031Orientation.signs 18 0x974292a1a97174a042a071a021a0a470a270a130a4109174a074a471a370734071407130)) = box27031_4_gram128_run0 := by decide +kernel

private theorem box27031_4_gram128_run : box27031_4_gram127_left.bind (run row27031Orientation.signs 18 0x974292a1a97174a042a071a021a0a470a270a130a4109174a074a471a370734071407130) = box27031_4_gram128_run0 :=
  box27031_4_gram128_run0_eq

def box27031_4_gram128 : Tree 12 := .close 18 0x974292a1a97174a042a071a021a0a470a270a130a4109174a074a471a370734071407130
private theorem box27031_4_gram128_checked : box27031_4_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram127_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram128_run (by decide +kernel)

private def box27031_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram127_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_4_gram129_run0 : Option (Grid 12) := box27031_4_gram129_run0Rows.map Grid.ofRows
private theorem box27031_4_gram129_run0_eq : (box27031_4_gram127_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_4_gram129_run0 := by decide +kernel

private theorem box27031_4_gram129_run : box27031_4_gram127_right.bind (run row27031Orientation.signs 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_4_gram129_run0 :=
  box27031_4_gram129_run0_eq

def box27031_4_gram129 : Tree 12 := .close 18 0x429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_4_gram129_checked : box27031_4_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram127_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram129_run (by decide +kernel)

def box27031_4_gram127 : Tree 12 := .split 3 0x73a0a130a410 0 7 (182168797330018) box27031_4_gram128 box27031_4_gram129
private theorem box27031_4_gram127_checked : box27031_4_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram127_run box27031_4_gram127_left_eq box27031_4_gram127_right_eq box27031_4_gram128_checked box27031_4_gram129_checked

def box27031_4_gram123 : Tree 12 := .split 0 0x0 0 10 (-134385244250003) box27031_4_gram124 box27031_4_gram127
private theorem box27031_4_gram123_checked : box27031_4_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram122_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram123_run box27031_4_gram123_left_eq box27031_4_gram123_right_eq box27031_4_gram124_checked box27031_4_gram127_checked

private def box27031_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram122_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470))).map Grid.toRows)
private def box27031_4_gram130_run0 : Option (Grid 12) := box27031_4_gram130_run0Rows.map Grid.ofRows
private theorem box27031_4_gram130_run0_eq : (box27031_4_gram122_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470)) = box27031_4_gram130_run0 := by decide +kernel

private theorem box27031_4_gram130_run : box27031_4_gram122_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470) = box27031_4_gram130_run0 :=
  box27031_4_gram130_run0_eq

def box27031_4_gram130 : Tree 12 := .close 8 0x3241423132a04270a340214042a7a470
private theorem box27031_4_gram130_checked : box27031_4_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram122_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram130_run (by decide +kernel)

def box27031_4_gram122 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-64837470614227) box27031_4_gram123 box27031_4_gram130
private theorem box27031_4_gram122_checked : box27031_4_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram122_run box27031_4_gram122_left_eq box27031_4_gram122_right_eq box27031_4_gram123_checked box27031_4_gram130_checked

def box27031_4_gram116 : Tree 12 := .split 1 0xa410 0 7 (158702531986860) box27031_4_gram117 box27031_4_gram122
private theorem box27031_4_gram116_checked : box27031_4_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram116_run box27031_4_gram116_left_eq box27031_4_gram116_right_eq box27031_4_gram117_checked box27031_4_gram122_checked

def box27031_4_gram110 : Tree 12 := .split 0 0x0 0 10 (-158135183724394) box27031_4_gram111 box27031_4_gram116
private theorem box27031_4_gram110_checked : box27031_4_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram110_run box27031_4_gram110_left_eq box27031_4_gram110_right_eq box27031_4_gram111_checked box27031_4_gram116_checked

def box27031_4_gram74 : Tree 12 := .split 1 0x7320 4 7 (-111770001300544) box27031_4_gram75 box27031_4_gram110
theorem box27031_4_gram74_checked : box27031_4_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram74_run box27031_4_gram74_left_eq box27031_4_gram74_right_eq box27031_4_gram75_checked box27031_4_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
