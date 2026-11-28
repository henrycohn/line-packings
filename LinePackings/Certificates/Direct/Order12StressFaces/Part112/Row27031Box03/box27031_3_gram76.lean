module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_3_gram76_run0 : Option (Grid 12) := box27031_3_gram76_run0Rows.map Grid.ofRows
private theorem box27031_3_gram76_run0_eq : (box27031_3_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_3_gram76_run0 := by decide +kernel

private theorem box27031_3_gram76_run : box27031_3_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_3_gram76_run0 :=
  box27031_3_gram76_run0_eq

private def box27031_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram76_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27031_3_gram76_left : Option (Grid 12) := box27031_3_gram76_leftRows.map Grid.ofRows
private theorem box27031_3_gram76_left_eq : splitChild? row27031Orientation.signs box27031_3_gram76_run0 0 0 4 7 (-111046945961444) false = box27031_3_gram76_left := by decide +kernel

private def box27031_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram76_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27031_3_gram76_right : Option (Grid 12) := box27031_3_gram76_rightRows.map Grid.ofRows
private theorem box27031_3_gram76_right_eq : splitChild? row27031Orientation.signs box27031_3_gram76_run0 0 0 4 7 (-111046945961444) true = box27031_3_gram76_right := by decide +kernel

private def box27031_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram76_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_3_gram77_run0 : Option (Grid 12) := box27031_3_gram77_run0Rows.map Grid.ofRows
private theorem box27031_3_gram77_run0_eq : (box27031_3_gram76_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_3_gram77_run0 := by decide +kernel

private theorem box27031_3_gram77_run : box27031_3_gram76_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_3_gram77_run0 :=
  box27031_3_gram77_run0_eq

private def box27031_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram77_run0 0 0 0 10 (-157668142971433) false).map Grid.toRows)
private def box27031_3_gram77_left : Option (Grid 12) := box27031_3_gram77_leftRows.map Grid.ofRows
private theorem box27031_3_gram77_left_eq : splitChild? row27031Orientation.signs box27031_3_gram77_run0 0 0 0 10 (-157668142971433) false = box27031_3_gram77_left := by decide +kernel

private def box27031_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram77_run0 0 0 0 10 (-157668142971433) true).map Grid.toRows)
private def box27031_3_gram77_right : Option (Grid 12) := box27031_3_gram77_rightRows.map Grid.ofRows
private theorem box27031_3_gram77_right_eq : splitChild? row27031Orientation.signs box27031_3_gram77_run0 0 0 0 10 (-157668142971433) true = box27031_3_gram77_right := by decide +kernel

private def box27031_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram77_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410))).map Grid.toRows)
private def box27031_3_gram78_run0 : Option (Grid 12) := box27031_3_gram78_run0Rows.map Grid.ofRows
private theorem box27031_3_gram78_run0_eq : (box27031_3_gram77_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410)) = box27031_3_gram78_run0 := by decide +kernel

private theorem box27031_3_gram78_run : box27031_3_gram77_left.bind (run row27031Orientation.signs 5 0xa230a341a130a320a410) = box27031_3_gram78_run0 :=
  box27031_3_gram78_run0_eq

private def box27031_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram78_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram78_left : Option (Grid 12) := box27031_3_gram78_leftRows.map Grid.ofRows
private theorem box27031_3_gram78_left_eq : splitChild? row27031Orientation.signs box27031_3_gram78_run0 0 0 0 7 (158156286363844) false = box27031_3_gram78_left := by decide +kernel

private def box27031_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram78_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram78_right : Option (Grid 12) := box27031_3_gram78_rightRows.map Grid.ofRows
private theorem box27031_3_gram78_right_eq : splitChild? row27031Orientation.signs box27031_3_gram78_run0 0 0 0 7 (158156286363844) true = box27031_3_gram78_right := by decide +kernel

private def box27031_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram78_left.bind (run row27031Orientation.signs 2 0xa320a270))).map Grid.toRows)
private def box27031_3_gram79_run0 : Option (Grid 12) := box27031_3_gram79_run0Rows.map Grid.ofRows
private theorem box27031_3_gram79_run0_eq : (box27031_3_gram78_left.bind (run row27031Orientation.signs 2 0xa320a270)) = box27031_3_gram79_run0 := by decide +kernel

private theorem box27031_3_gram79_run : box27031_3_gram78_left.bind (run row27031Orientation.signs 2 0xa320a270) = box27031_3_gram79_run0 :=
  box27031_3_gram79_run0_eq

private def box27031_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram79_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram79_left : Option (Grid 12) := box27031_3_gram79_leftRows.map Grid.ofRows
private theorem box27031_3_gram79_left_eq : splitChild? row27031Orientation.signs box27031_3_gram79_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram79_left := by decide +kernel

private def box27031_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram79_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram79_right : Option (Grid 12) := box27031_3_gram79_rightRows.map Grid.ofRows
private theorem box27031_3_gram79_right_eq : splitChild? row27031Orientation.signs box27031_3_gram79_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram79_right := by decide +kernel

private def box27031_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram79_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_3_gram80_run0 : Option (Grid 12) := box27031_3_gram80_run0Rows.map Grid.ofRows
private theorem box27031_3_gram80_run0_eq : (box27031_3_gram79_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_3_gram80_run0 := by decide +kernel

private theorem box27031_3_gram80_run : box27031_3_gram79_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_3_gram80_run0 :=
  box27031_3_gram80_run0_eq

private def box27031_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram80_run0 0 0 0 10 (-181466884868839) false).map Grid.toRows)
private def box27031_3_gram80_left : Option (Grid 12) := box27031_3_gram80_leftRows.map Grid.ofRows
private theorem box27031_3_gram80_left_eq : splitChild? row27031Orientation.signs box27031_3_gram80_run0 0 0 0 10 (-181466884868839) false = box27031_3_gram80_left := by decide +kernel

private def box27031_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram80_run0 0 0 0 10 (-181466884868839) true).map Grid.toRows)
private def box27031_3_gram80_right : Option (Grid 12) := box27031_3_gram80_rightRows.map Grid.ofRows
private theorem box27031_3_gram80_right_eq : splitChild? row27031Orientation.signs box27031_3_gram80_run0 0 0 0 10 (-181466884868839) true = box27031_3_gram80_right := by decide +kernel

private def box27031_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram80_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_3_gram81_run0 : Option (Grid 12) := box27031_3_gram81_run0Rows.map Grid.ofRows
private theorem box27031_3_gram81_run0_eq : (box27031_3_gram80_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_3_gram81_run0 := by decide +kernel

private theorem box27031_3_gram81_run : box27031_3_gram80_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_3_gram81_run0 :=
  box27031_3_gram81_run0_eq

def box27031_3_gram81 : Tree 12 := .close 1 0xa210
private theorem box27031_3_gram81_checked : box27031_3_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram81_run (by decide +kernel)

private def box27031_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram80_right.bind (run row27031Orientation.signs 31 0x429792a4a4724231324021402130421032104297214392a1324021304210214342313240429792a142312130a97132a0a430a130a32042a7a270a230a310))).map Grid.toRows)
private def box27031_3_gram82_run0 : Option (Grid 12) := box27031_3_gram82_run0Rows.map Grid.ofRows
private theorem box27031_3_gram82_run0_eq : (box27031_3_gram80_right.bind (run row27031Orientation.signs 31 0x429792a4a4724231324021402130421032104297214392a1324021304210214342313240429792a142312130a97132a0a430a130a32042a7a270a230a310)) = box27031_3_gram82_run0 := by decide +kernel

private theorem box27031_3_gram82_run : box27031_3_gram80_right.bind (run row27031Orientation.signs 31 0x429792a4a4724231324021402130421032104297214392a1324021304210214342313240429792a142312130a97132a0a430a130a32042a7a270a230a310) = box27031_3_gram82_run0 :=
  box27031_3_gram82_run0_eq

def box27031_3_gram82 : Tree 12 := .close 31 0x429792a4a4724231324021402130421032104297214392a1324021304210214342313240429792a142312130a97132a0a430a130a32042a7a270a230a310
private theorem box27031_3_gram82_checked : box27031_3_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram82_run (by decide +kernel)

def box27031_3_gram80 : Tree 12 := .split 3 0x917471947140 0 10 (-181466884868839) box27031_3_gram81 box27031_3_gram82
private theorem box27031_3_gram80_checked : box27031_3_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram80_run box27031_3_gram80_left_eq box27031_3_gram80_right_eq box27031_3_gram81_checked box27031_3_gram82_checked

private theorem box27031_3_gram83_run : box27031_3_gram79_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram79_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram79_right

private def box27031_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram79_right 0 0 0 10 (-181466884868839) false).map Grid.toRows)
private def box27031_3_gram83_left : Option (Grid 12) := box27031_3_gram83_leftRows.map Grid.ofRows
private theorem box27031_3_gram83_left_eq : splitChild? row27031Orientation.signs box27031_3_gram79_right 0 0 0 10 (-181466884868839) false = box27031_3_gram83_left := by decide +kernel

private def box27031_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram79_right 0 0 0 10 (-181466884868839) true).map Grid.toRows)
private def box27031_3_gram83_right : Option (Grid 12) := box27031_3_gram83_rightRows.map Grid.ofRows
private theorem box27031_3_gram83_right_eq : splitChild? row27031Orientation.signs box27031_3_gram79_right 0 0 0 10 (-181466884868839) true = box27031_3_gram83_right := by decide +kernel

private def box27031_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram83_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_3_gram84_run0 : Option (Grid 12) := box27031_3_gram84_run0Rows.map Grid.ofRows
private theorem box27031_3_gram84_run0_eq : (box27031_3_gram83_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_3_gram84_run0 := by decide +kernel

private theorem box27031_3_gram84_run : box27031_3_gram83_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_3_gram84_run0 :=
  box27031_3_gram84_run0_eq

def box27031_3_gram84 : Tree 12 := .close 1 0xa210
private theorem box27031_3_gram84_checked : box27031_3_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram83_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram84_run (by decide +kernel)

private def box27031_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram83_right.bind (run row27031Orientation.signs 22 0x40323241423132a0215052402140a23042302130a32042a754a150a1a341a43132a0a470a270a230a130a310))).map Grid.toRows)
private def box27031_3_gram85_run0 : Option (Grid 12) := box27031_3_gram85_run0Rows.map Grid.ofRows
private theorem box27031_3_gram85_run0_eq : (box27031_3_gram83_right.bind (run row27031Orientation.signs 22 0x40323241423132a0215052402140a23042302130a32042a754a150a1a341a43132a0a470a270a230a130a310)) = box27031_3_gram85_run0 := by decide +kernel

private theorem box27031_3_gram85_run : box27031_3_gram83_right.bind (run row27031Orientation.signs 22 0x40323241423132a0215052402140a23042302130a32042a754a150a1a341a43132a0a470a270a230a130a310) = box27031_3_gram85_run0 :=
  box27031_3_gram85_run0_eq

def box27031_3_gram85 : Tree 12 := .close 22 0x40323241423132a0215052402140a23042302130a32042a754a150a1a341a43132a0a470a270a230a130a310
private theorem box27031_3_gram85_checked : box27031_3_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram83_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram85_run (by decide +kernel)

def box27031_3_gram83 : Tree 12 := .split 0 0x0 0 10 (-181466884868839) box27031_3_gram84 box27031_3_gram85
private theorem box27031_3_gram83_checked : box27031_3_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram79_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram83_run box27031_3_gram83_left_eq box27031_3_gram83_right_eq box27031_3_gram84_checked box27031_3_gram85_checked

def box27031_3_gram79 : Tree 12 := .split 2 0xa320a270 4 7 (-158156286363845) box27031_3_gram80 box27031_3_gram83
private theorem box27031_3_gram79_checked : box27031_3_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram78_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram79_run box27031_3_gram79_left_eq box27031_3_gram79_right_eq box27031_3_gram80_checked box27031_3_gram83_checked

private def box27031_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram78_right.bind (run row27031Orientation.signs 32 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a130321021a7a372a34173a0a230a1302130321021a7a372a341a13021303210a3722130321021a773a0a2302130321021a7a341a1302130a320a2703270734071307320))).map Grid.toRows)
private def box27031_3_gram86_run0 : Option (Grid 12) := box27031_3_gram86_run0Rows.map Grid.ofRows
private theorem box27031_3_gram86_run0_eq : (box27031_3_gram78_right.bind (run row27031Orientation.signs 32 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a130321021a7a372a34173a0a230a1302130321021a7a372a341a13021303210a3722130321021a773a0a2302130321021a7a341a1302130a320a2703270734071307320)) = box27031_3_gram86_run0 := by decide +kernel

private def box27031_3_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram86_run0.bind (run row27031Orientation.signs 15 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a1303210))).map Grid.toRows)
private def box27031_3_gram86_run32 : Option (Grid 12) := box27031_3_gram86_run32Rows.map Grid.ofRows
private theorem box27031_3_gram86_run32_eq : (box27031_3_gram86_run0.bind (run row27031Orientation.signs 15 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a1303210)) = box27031_3_gram86_run32 := by decide +kernel

private theorem box27031_3_gram86_run : box27031_3_gram78_right.bind (run row27031Orientation.signs 47 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a130321021a7a372a34173a0a230a1302130321021a7a372a341a13021303210a3722130321021a773a0a2302130321021a7a341a1302130a320a2703270734071307320) = box27031_3_gram86_run32 :=
  run_from_eq row27031Orientation.signs 32 15 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a130321021a7a372a34173a0a230a1302130321021a7a372a341a13021303210a3722130321021a773a0a2302130321021a7a341a1302130a320a2703270734071307320 box27031_3_gram86_run0_eq (box27031_3_gram86_run32_eq)

def box27031_3_gram86 : Tree 12 := .close 47 0x312032a721a7a230732032a7a341a230a130a372a34173a0a230a130321021a7a372a34173a0a230a1302130321021a7a372a341a13021303210a3722130321021a773a0a2302130321021a7a341a1302130a320a2703270734071307320
private theorem box27031_3_gram86_checked : box27031_3_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram86_run (by decide +kernel)

def box27031_3_gram78 : Tree 12 := .split 5 0xa230a341a130a320a410 0 7 (158156286363844) box27031_3_gram79 box27031_3_gram86
private theorem box27031_3_gram78_checked : box27031_3_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram77_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram78_run box27031_3_gram78_left_eq box27031_3_gram78_right_eq box27031_3_gram79_checked box27031_3_gram86_checked

private theorem box27031_3_gram87_run : box27031_3_gram77_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram77_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram77_right

private def box27031_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram77_right 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram87_left : Option (Grid 12) := box27031_3_gram87_leftRows.map Grid.ofRows
private theorem box27031_3_gram87_left_eq : splitChild? row27031Orientation.signs box27031_3_gram77_right 0 0 0 7 (158156286363844) false = box27031_3_gram87_left := by decide +kernel

private def box27031_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram77_right 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram87_right : Option (Grid 12) := box27031_3_gram87_rightRows.map Grid.ofRows
private theorem box27031_3_gram87_right_eq : splitChild? row27031Orientation.signs box27031_3_gram77_right 0 0 0 7 (158156286363844) true = box27031_3_gram87_right := by decide +kernel

private theorem box27031_3_gram88_run : box27031_3_gram87_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram87_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram87_left

private def box27031_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram87_left 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram88_left : Option (Grid 12) := box27031_3_gram88_leftRows.map Grid.ofRows
private theorem box27031_3_gram88_left_eq : splitChild? row27031Orientation.signs box27031_3_gram87_left 0 0 4 7 (-158156286363845) false = box27031_3_gram88_left := by decide +kernel

private def box27031_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram87_left 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram88_right : Option (Grid 12) := box27031_3_gram88_rightRows.map Grid.ofRows
private theorem box27031_3_gram88_right_eq : splitChild? row27031Orientation.signs box27031_3_gram87_left 0 0 4 7 (-158156286363845) true = box27031_3_gram88_right := by decide +kernel

private def box27031_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram88_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_3_gram89_run0 : Option (Grid 12) := box27031_3_gram89_run0Rows.map Grid.ofRows
private theorem box27031_3_gram89_run0_eq : (box27031_3_gram88_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_3_gram89_run0 := by decide +kernel

private theorem box27031_3_gram89_run : box27031_3_gram88_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_3_gram89_run0 :=
  box27031_3_gram89_run0_eq

private def box27031_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram89_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram89_left : Option (Grid 12) := box27031_3_gram89_leftRows.map Grid.ofRows
private theorem box27031_3_gram89_left_eq : splitChild? row27031Orientation.signs box27031_3_gram89_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram89_left := by decide +kernel

private def box27031_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram89_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram89_right : Option (Grid 12) := box27031_3_gram89_rightRows.map Grid.ofRows
private theorem box27031_3_gram89_right_eq : splitChild? row27031Orientation.signs box27031_3_gram89_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram89_right := by decide +kernel

private def box27031_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram89_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_3_gram90_run0 : Option (Grid 12) := box27031_3_gram90_run0Rows.map Grid.ofRows
private theorem box27031_3_gram90_run0_eq : (box27031_3_gram89_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340)) = box27031_3_gram90_run0 := by decide +kernel

private theorem box27031_3_gram90_run : box27031_3_gram89_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340) = box27031_3_gram90_run0 :=
  box27031_3_gram90_run0_eq

private def box27031_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram90_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram90_left : Option (Grid 12) := box27031_3_gram90_leftRows.map Grid.ofRows
private theorem box27031_3_gram90_left_eq : splitChild? row27031Orientation.signs box27031_3_gram90_run0 0 0 0 7 (134601616162643) false = box27031_3_gram90_left := by decide +kernel

private def box27031_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram90_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram90_right : Option (Grid 12) := box27031_3_gram90_rightRows.map Grid.ofRows
private theorem box27031_3_gram90_right_eq : splitChild? row27031Orientation.signs box27031_3_gram90_run0 0 0 0 7 (134601616162643) true = box27031_3_gram90_right := by decide +kernel

private def box27031_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram90_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a13240429791a492a1a971a430a1302130a320423132a0a370a270))).map Grid.toRows)
private def box27031_3_gram91_run0 : Option (Grid 12) := box27031_3_gram91_run0Rows.map Grid.ofRows
private theorem box27031_3_gram91_run0_eq : (box27031_3_gram90_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a13240429791a492a1a971a430a1302130a320423132a0a370a270)) = box27031_3_gram91_run0 := by decide +kernel

private theorem box27031_3_gram91_run : box27031_3_gram90_left.bind (run row27031Orientation.signs 20 0x21402130421032104297214392a13240429791a492a1a971a430a1302130a320423132a0a370a270) = box27031_3_gram91_run0 :=
  box27031_3_gram91_run0_eq

def box27031_3_gram91 : Tree 12 := .close 20 0x21402130421032104297214392a13240429791a492a1a971a430a1302130a320423132a0a370a270
private theorem box27031_3_gram91_checked : box27031_3_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram90_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram91_run (by decide +kernel)

private def box27031_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram90_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320))).map Grid.toRows)
private def box27031_3_gram92_run0 : Option (Grid 12) := box27031_3_gram92_run0Rows.map Grid.ofRows
private theorem box27031_3_gram92_run0_eq : (box27031_3_gram90_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320)) = box27031_3_gram92_run0 := by decide +kernel

private theorem box27031_3_gram92_run : box27031_3_gram90_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320) = box27031_3_gram92_run0 :=
  box27031_3_gram92_run0_eq

def box27031_3_gram92 : Tree 12 := .close 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320
private theorem box27031_3_gram92_checked : box27031_3_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram90_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram92_run (by decide +kernel)

def box27031_3_gram90 : Tree 12 := .split 7 0x4297213032a0a130a320a270a340 0 7 (134601616162643) box27031_3_gram91 box27031_3_gram92
private theorem box27031_3_gram90_checked : box27031_3_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram89_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram90_run box27031_3_gram90_left_eq box27031_3_gram90_right_eq box27031_3_gram91_checked box27031_3_gram92_checked

private def box27031_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram89_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_3_gram93_run0 : Option (Grid 12) := box27031_3_gram93_run0Rows.map Grid.ofRows
private theorem box27031_3_gram93_run0_eq : (box27031_3_gram89_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_3_gram93_run0 := by decide +kernel

private theorem box27031_3_gram93_run : box27031_3_gram89_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_3_gram93_run0 :=
  box27031_3_gram93_run0_eq

private def box27031_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram93_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram93_left : Option (Grid 12) := box27031_3_gram93_leftRows.map Grid.ofRows
private theorem box27031_3_gram93_left_eq : splitChild? row27031Orientation.signs box27031_3_gram93_run0 0 0 0 7 (134601616162643) false = box27031_3_gram93_left := by decide +kernel

private def box27031_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram93_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram93_right : Option (Grid 12) := box27031_3_gram93_rightRows.map Grid.ofRows
private theorem box27031_3_gram93_right_eq : splitChild? row27031Orientation.signs box27031_3_gram93_run0 0 0 0 7 (134601616162643) true = box27031_3_gram93_right := by decide +kernel

private def box27031_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram93_left.bind (run row27031Orientation.signs 27 0x312021404297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_3_gram94_run0 : Option (Grid 12) := box27031_3_gram94_run0Rows.map Grid.ofRows
private theorem box27031_3_gram94_run0_eq : (box27031_3_gram93_left.bind (run row27031Orientation.signs 27 0x312021404297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140)) = box27031_3_gram94_run0 := by decide +kernel

private theorem box27031_3_gram94_run : box27031_3_gram93_left.bind (run row27031Orientation.signs 27 0x312021404297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140) = box27031_3_gram94_run0 :=
  box27031_3_gram94_run0_eq

def box27031_3_gram94 : Tree 12 := .close 27 0x312021404297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140
private theorem box27031_3_gram94_checked : box27031_3_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram94_run (by decide +kernel)

private def box27031_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram93_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071407320))).map Grid.toRows)
private def box27031_3_gram95_run0 : Option (Grid 12) := box27031_3_gram95_run0Rows.map Grid.ofRows
private theorem box27031_3_gram95_run0_eq : (box27031_3_gram93_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071407320)) = box27031_3_gram95_run0 := by decide +kernel

private theorem box27031_3_gram95_run : box27031_3_gram93_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071407320) = box27031_3_gram95_run0 :=
  box27031_3_gram95_run0_eq

def box27031_3_gram95 : Tree 12 := .close 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071407320
private theorem box27031_3_gram95_checked : box27031_3_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram93_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram95_run (by decide +kernel)

def box27031_3_gram93 : Tree 12 := .split 1 0xa340 0 7 (134601616162643) box27031_3_gram94 box27031_3_gram95
private theorem box27031_3_gram93_checked : box27031_3_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram89_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram93_run box27031_3_gram93_left_eq box27031_3_gram93_right_eq box27031_3_gram94_checked box27031_3_gram95_checked

def box27031_3_gram89 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-133869401074027) box27031_3_gram90 box27031_3_gram93
private theorem box27031_3_gram89_checked : box27031_3_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram89_run box27031_3_gram89_left_eq box27031_3_gram89_right_eq box27031_3_gram90_checked box27031_3_gram93_checked

private theorem box27031_3_gram96_run : box27031_3_gram88_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram88_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram88_right

private def box27031_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram88_right 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram96_left : Option (Grid 12) := box27031_3_gram96_leftRows.map Grid.ofRows
private theorem box27031_3_gram96_left_eq : splitChild? row27031Orientation.signs box27031_3_gram88_right 0 0 0 10 (-133869401074027) false = box27031_3_gram96_left := by decide +kernel

private def box27031_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram88_right 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram96_right : Option (Grid 12) := box27031_3_gram96_rightRows.map Grid.ofRows
private theorem box27031_3_gram96_right_eq : splitChild? row27031Orientation.signs box27031_3_gram88_right 0 0 0 10 (-133869401074027) true = box27031_3_gram96_right := by decide +kernel

private def box27031_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram96_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_3_gram97_run0 : Option (Grid 12) := box27031_3_gram97_run0Rows.map Grid.ofRows
private theorem box27031_3_gram97_run0_eq : (box27031_3_gram96_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_3_gram97_run0 := by decide +kernel

private theorem box27031_3_gram97_run : box27031_3_gram96_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_3_gram97_run0 :=
  box27031_3_gram97_run0_eq

private def box27031_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram97_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram97_left : Option (Grid 12) := box27031_3_gram97_leftRows.map Grid.ofRows
private theorem box27031_3_gram97_left_eq : splitChild? row27031Orientation.signs box27031_3_gram97_run0 0 0 0 7 (134601616162643) false = box27031_3_gram97_left := by decide +kernel

private def box27031_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram97_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram97_right : Option (Grid 12) := box27031_3_gram97_rightRows.map Grid.ofRows
private theorem box27031_3_gram97_right_eq : splitChild? row27031Orientation.signs box27031_3_gram97_run0 0 0 0 7 (134601616162643) true = box27031_3_gram97_right := by decide +kernel

private def box27031_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram97_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_3_gram98_run0 : Option (Grid 12) := box27031_3_gram98_run0Rows.map Grid.ofRows
private theorem box27031_3_gram98_run0_eq : (box27031_3_gram97_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_3_gram98_run0 := by decide +kernel

private theorem box27031_3_gram98_run : box27031_3_gram97_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_3_gram98_run0 :=
  box27031_3_gram98_run0_eq

def box27031_3_gram98 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_3_gram98_checked : box27031_3_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram98_run (by decide +kernel)

private def box27031_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram97_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_3_gram99_run0 : Option (Grid 12) := box27031_3_gram99_run0Rows.map Grid.ofRows
private theorem box27031_3_gram99_run0_eq : (box27031_3_gram97_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320)) = box27031_3_gram99_run0 := by decide +kernel

private theorem box27031_3_gram99_run : box27031_3_gram97_right.bind (run row27031Orientation.signs 13 0xa094907292a1a971a430a1309174a370a2707340714071307320) = box27031_3_gram99_run0 :=
  box27031_3_gram99_run0_eq

def box27031_3_gram99 : Tree 12 := .close 13 0xa094907292a1a971a430a1309174a370a2707340714071307320
private theorem box27031_3_gram99_checked : box27031_3_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram97_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram99_run (by decide +kernel)

def box27031_3_gram97 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (134601616162643) box27031_3_gram98 box27031_3_gram99
private theorem box27031_3_gram97_checked : box27031_3_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram96_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram97_run box27031_3_gram97_left_eq box27031_3_gram97_right_eq box27031_3_gram98_checked box27031_3_gram99_checked

private def box27031_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram96_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310))).map Grid.toRows)
private def box27031_3_gram100_run0 : Option (Grid 12) := box27031_3_gram100_run0Rows.map Grid.ofRows
private theorem box27031_3_gram100_run0_eq : (box27031_3_gram96_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310)) = box27031_3_gram100_run0 := by decide +kernel

private theorem box27031_3_gram100_run : box27031_3_gram96_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310) = box27031_3_gram100_run0 :=
  box27031_3_gram100_run0_eq

private def box27031_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram100_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27031_3_gram100_left : Option (Grid 12) := box27031_3_gram100_leftRows.map Grid.ofRows
private theorem box27031_3_gram100_left_eq : splitChild? row27031Orientation.signs box27031_3_gram100_run0 0 0 0 7 (134601616162643) false = box27031_3_gram100_left := by decide +kernel

private def box27031_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram100_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27031_3_gram100_right : Option (Grid 12) := box27031_3_gram100_rightRows.map Grid.ofRows
private theorem box27031_3_gram100_right_eq : splitChild? row27031Orientation.signs box27031_3_gram100_run0 0 0 0 7 (134601616162643) true = box27031_3_gram100_right := by decide +kernel

private def box27031_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram100_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130))).map Grid.toRows)
private def box27031_3_gram101_run0 : Option (Grid 12) := box27031_3_gram101_run0Rows.map Grid.ofRows
private theorem box27031_3_gram101_run0_eq : (box27031_3_gram100_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130)) = box27031_3_gram101_run0 := by decide +kernel

private theorem box27031_3_gram101_run : box27031_3_gram100_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130) = box27031_3_gram101_run0 :=
  box27031_3_gram101_run0_eq

def box27031_3_gram101 : Tree 12 := .close 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130
private theorem box27031_3_gram101_checked : box27031_3_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram101_run (by decide +kernel)

private def box27031_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram100_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_3_gram102_run0 : Option (Grid 12) := box27031_3_gram102_run0Rows.map Grid.ofRows
private theorem box27031_3_gram102_run0_eq : (box27031_3_gram100_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320)) = box27031_3_gram102_run0 := by decide +kernel

private theorem box27031_3_gram102_run : box27031_3_gram100_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320) = box27031_3_gram102_run0 :=
  box27031_3_gram102_run0_eq

def box27031_3_gram102 : Tree 12 := .close 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320
private theorem box27031_3_gram102_checked : box27031_3_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram102_run (by decide +kernel)

def box27031_3_gram100 : Tree 12 := .split 8 0x42312130423073a032a0a270a410a310 0 7 (134601616162643) box27031_3_gram101 box27031_3_gram102
private theorem box27031_3_gram100_checked : box27031_3_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram96_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram100_run box27031_3_gram100_left_eq box27031_3_gram100_right_eq box27031_3_gram101_checked box27031_3_gram102_checked

def box27031_3_gram96 : Tree 12 := .split 0 0x0 0 10 (-133869401074027) box27031_3_gram97 box27031_3_gram100
private theorem box27031_3_gram96_checked : box27031_3_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram88_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram96_run box27031_3_gram96_left_eq box27031_3_gram96_right_eq box27031_3_gram97_checked box27031_3_gram100_checked

def box27031_3_gram88 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box27031_3_gram89 box27031_3_gram96
private theorem box27031_3_gram88_checked : box27031_3_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram88_run box27031_3_gram88_left_eq box27031_3_gram88_right_eq box27031_3_gram89_checked box27031_3_gram96_checked

private def box27031_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram87_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_3_gram103_run0 : Option (Grid 12) := box27031_3_gram103_run0Rows.map Grid.ofRows
private theorem box27031_3_gram103_run0_eq : (box27031_3_gram87_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_3_gram103_run0 := by decide +kernel

private theorem box27031_3_gram103_run : box27031_3_gram87_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_3_gram103_run0 :=
  box27031_3_gram103_run0_eq

private def box27031_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram103_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram103_left : Option (Grid 12) := box27031_3_gram103_leftRows.map Grid.ofRows
private theorem box27031_3_gram103_left_eq : splitChild? row27031Orientation.signs box27031_3_gram103_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram103_left := by decide +kernel

private def box27031_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram103_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram103_right : Option (Grid 12) := box27031_3_gram103_rightRows.map Grid.ofRows
private theorem box27031_3_gram103_right_eq : splitChild? row27031Orientation.signs box27031_3_gram103_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram103_right := by decide +kernel

private def box27031_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram103_left.bind (run row27031Orientation.signs 7 0x21309174a4977194327073407140))).map Grid.toRows)
private def box27031_3_gram104_run0 : Option (Grid 12) := box27031_3_gram104_run0Rows.map Grid.ofRows
private theorem box27031_3_gram104_run0_eq : (box27031_3_gram103_left.bind (run row27031Orientation.signs 7 0x21309174a4977194327073407140)) = box27031_3_gram104_run0 := by decide +kernel

private theorem box27031_3_gram104_run : box27031_3_gram103_left.bind (run row27031Orientation.signs 7 0x21309174a4977194327073407140) = box27031_3_gram104_run0 :=
  box27031_3_gram104_run0_eq

private def box27031_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram104_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram104_left : Option (Grid 12) := box27031_3_gram104_leftRows.map Grid.ofRows
private theorem box27031_3_gram104_left_eq : splitChild? row27031Orientation.signs box27031_3_gram104_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram104_left := by decide +kernel

private def box27031_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram104_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram104_right : Option (Grid 12) := box27031_3_gram104_rightRows.map Grid.ofRows
private theorem box27031_3_gram104_right_eq : splitChild? row27031Orientation.signs box27031_3_gram104_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram104_right := by decide +kernel

private def box27031_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram104_left.bind (run row27031Orientation.signs 15 0x214021304210321021434231213032104297219792a1a971a270a130a320))).map Grid.toRows)
private def box27031_3_gram105_run0 : Option (Grid 12) := box27031_3_gram105_run0Rows.map Grid.ofRows
private theorem box27031_3_gram105_run0_eq : (box27031_3_gram104_left.bind (run row27031Orientation.signs 15 0x214021304210321021434231213032104297219792a1a971a270a130a320)) = box27031_3_gram105_run0 := by decide +kernel

private theorem box27031_3_gram105_run : box27031_3_gram104_left.bind (run row27031Orientation.signs 15 0x214021304210321021434231213032104297219792a1a971a270a130a320) = box27031_3_gram105_run0 :=
  box27031_3_gram105_run0_eq

def box27031_3_gram105 : Tree 12 := .close 15 0x214021304210321021434231213032104297219792a1a971a270a130a320
private theorem box27031_3_gram105_checked : box27031_3_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram104_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram105_run (by decide +kernel)

private def box27031_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram104_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a270a1302130a3204297703232a0a270a340))).map Grid.toRows)
private def box27031_3_gram106_run0 : Option (Grid 12) := box27031_3_gram106_run0Rows.map Grid.ofRows
private theorem box27031_3_gram106_run0_eq : (box27031_3_gram104_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a270a1302130a3204297703232a0a270a340)) = box27031_3_gram106_run0 := by decide +kernel

private theorem box27031_3_gram106_run : box27031_3_gram104_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a270a1302130a3204297703232a0a270a340) = box27031_3_gram106_run0 :=
  box27031_3_gram106_run0_eq

def box27031_3_gram106 : Tree 12 := .close 17 0x432121402130429792a1a971423132a0a270a1302130a3204297703232a0a270a340
private theorem box27031_3_gram106_checked : box27031_3_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram104_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram106_run (by decide +kernel)

def box27031_3_gram104 : Tree 12 := .split 7 0x21309174a4977194327073407140 0 10 (-133869401074027) box27031_3_gram105 box27031_3_gram106
private theorem box27031_3_gram104_checked : box27031_3_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram104_run box27031_3_gram104_left_eq box27031_3_gram104_right_eq box27031_3_gram105_checked box27031_3_gram106_checked

private def box27031_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram103_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_3_gram107_run0 : Option (Grid 12) := box27031_3_gram107_run0Rows.map Grid.ofRows
private theorem box27031_3_gram107_run0_eq : (box27031_3_gram103_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_3_gram107_run0 := by decide +kernel

private theorem box27031_3_gram107_run : box27031_3_gram103_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_3_gram107_run0 :=
  box27031_3_gram107_run0_eq

private def box27031_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram107_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram107_left : Option (Grid 12) := box27031_3_gram107_leftRows.map Grid.ofRows
private theorem box27031_3_gram107_left_eq : splitChild? row27031Orientation.signs box27031_3_gram107_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram107_left := by decide +kernel

private def box27031_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram107_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram107_right : Option (Grid 12) := box27031_3_gram107_rightRows.map Grid.ofRows
private theorem box27031_3_gram107_right_eq : splitChild? row27031Orientation.signs box27031_3_gram107_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram107_right := by decide +kernel

private def box27031_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram107_left.bind (run row27031Orientation.signs 32 0x402121402130421032104297214392a132402130429792a1423132402130214342313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_3_gram108_run0 : Option (Grid 12) := box27031_3_gram108_run0Rows.map Grid.ofRows
private theorem box27031_3_gram108_run0_eq : (box27031_3_gram107_left.bind (run row27031Orientation.signs 32 0x402121402130421032104297214392a132402130429792a1423132402130214342313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_3_gram108_run0 := by decide +kernel

private def box27031_3_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram108_run0.bind (run row27031Orientation.signs 1 0x4021))).map Grid.toRows)
private def box27031_3_gram108_run32 : Option (Grid 12) := box27031_3_gram108_run32Rows.map Grid.ofRows
private theorem box27031_3_gram108_run32_eq : (box27031_3_gram108_run0.bind (run row27031Orientation.signs 1 0x4021)) = box27031_3_gram108_run32 := by decide +kernel

private theorem box27031_3_gram108_run : box27031_3_gram107_left.bind (run row27031Orientation.signs 33 0x402121402130421032104297214392a132402130429792a1423132402130214342313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_3_gram108_run32 :=
  run_from_eq row27031Orientation.signs 32 1 0x402121402130421032104297214392a132402130429792a1423132402130214342313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310 box27031_3_gram108_run0_eq (box27031_3_gram108_run32_eq)

def box27031_3_gram108 : Tree 12 := .close 33 0x402121402130421032104297214392a132402130429792a1423132402130214342313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_3_gram108_checked : box27031_3_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram108_run (by decide +kernel)

private def box27031_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram107_right.bind (run row27031Orientation.signs 5 0x42314230213032a0a310))).map Grid.toRows)
private def box27031_3_gram109_run0 : Option (Grid 12) := box27031_3_gram109_run0Rows.map Grid.ofRows
private theorem box27031_3_gram109_run0_eq : (box27031_3_gram107_right.bind (run row27031Orientation.signs 5 0x42314230213032a0a310)) = box27031_3_gram109_run0 := by decide +kernel

private theorem box27031_3_gram109_run : box27031_3_gram107_right.bind (run row27031Orientation.signs 5 0x42314230213032a0a310) = box27031_3_gram109_run0 :=
  box27031_3_gram109_run0_eq

private def box27031_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram109_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram109_left : Option (Grid 12) := box27031_3_gram109_leftRows.map Grid.ofRows
private theorem box27031_3_gram109_left_eq : splitChild? row27031Orientation.signs box27031_3_gram109_run0 0 0 0 7 (181710956565044) false = box27031_3_gram109_left := by decide +kernel

private def box27031_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram109_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram109_right : Option (Grid 12) := box27031_3_gram109_rightRows.map Grid.ofRows
private theorem box27031_3_gram109_right_eq : splitChild? row27031Orientation.signs box27031_3_gram109_run0 0 0 0 7 (181710956565044) true = box27031_3_gram109_right := by decide +kernel

private def box27031_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram109_left.bind (run row27031Orientation.signs 16 0x432121a032402140429792a1a971a1302130917432a07130a320a27073407140))).map Grid.toRows)
private def box27031_3_gram110_run0 : Option (Grid 12) := box27031_3_gram110_run0Rows.map Grid.ofRows
private theorem box27031_3_gram110_run0_eq : (box27031_3_gram109_left.bind (run row27031Orientation.signs 16 0x432121a032402140429792a1a971a1302130917432a07130a320a27073407140)) = box27031_3_gram110_run0 := by decide +kernel

private theorem box27031_3_gram110_run : box27031_3_gram109_left.bind (run row27031Orientation.signs 16 0x432121a032402140429792a1a971a1302130917432a07130a320a27073407140) = box27031_3_gram110_run0 :=
  box27031_3_gram110_run0_eq

def box27031_3_gram110 : Tree 12 := .close 16 0x432121a032402140429792a1a971a1302130917432a07130a320a27073407140
private theorem box27031_3_gram110_checked : box27031_3_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram109_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram110_run (by decide +kernel)

private def box27031_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram109_right.bind (run row27031Orientation.signs 15 0x432132402140429792a1a971a1302130a3209174a2703270734071307320))).map Grid.toRows)
private def box27031_3_gram111_run0 : Option (Grid 12) := box27031_3_gram111_run0Rows.map Grid.ofRows
private theorem box27031_3_gram111_run0_eq : (box27031_3_gram109_right.bind (run row27031Orientation.signs 15 0x432132402140429792a1a971a1302130a3209174a2703270734071307320)) = box27031_3_gram111_run0 := by decide +kernel

private theorem box27031_3_gram111_run : box27031_3_gram109_right.bind (run row27031Orientation.signs 15 0x432132402140429792a1a971a1302130a3209174a2703270734071307320) = box27031_3_gram111_run0 :=
  box27031_3_gram111_run0_eq

def box27031_3_gram111 : Tree 12 := .close 15 0x432132402140429792a1a971a1302130a3209174a2703270734071307320
private theorem box27031_3_gram111_checked : box27031_3_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram109_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram111_run (by decide +kernel)

def box27031_3_gram109 : Tree 12 := .split 5 0x42314230213032a0a310 0 7 (181710956565044) box27031_3_gram110 box27031_3_gram111
private theorem box27031_3_gram109_checked : box27031_3_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram107_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram109_run box27031_3_gram109_left_eq box27031_3_gram109_right_eq box27031_3_gram110_checked box27031_3_gram111_checked

def box27031_3_gram107 : Tree 12 := .split 2 0x91747140 0 10 (-133869401074027) box27031_3_gram108 box27031_3_gram109
private theorem box27031_3_gram107_checked : box27031_3_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram107_run box27031_3_gram107_left_eq box27031_3_gram107_right_eq box27031_3_gram108_checked box27031_3_gram109_checked

def box27031_3_gram103 : Tree 12 := .split 2 0xa2707320 4 7 (-158156286363845) box27031_3_gram104 box27031_3_gram107
private theorem box27031_3_gram103_checked : box27031_3_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram103_run box27031_3_gram103_left_eq box27031_3_gram103_right_eq box27031_3_gram104_checked box27031_3_gram107_checked

def box27031_3_gram87 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27031_3_gram88 box27031_3_gram103
private theorem box27031_3_gram87_checked : box27031_3_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram77_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram87_run box27031_3_gram87_left_eq box27031_3_gram87_right_eq box27031_3_gram88_checked box27031_3_gram103_checked

def box27031_3_gram77 : Tree 12 := .split 1 0x7194 0 10 (-157668142971433) box27031_3_gram78 box27031_3_gram87
private theorem box27031_3_gram77_checked : box27031_3_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram76_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram77_run box27031_3_gram77_left_eq box27031_3_gram77_right_eq box27031_3_gram78_checked box27031_3_gram87_checked

private theorem box27031_3_gram112_run : box27031_3_gram76_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram76_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram76_right

private def box27031_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram76_right 0 0 0 10 (-157668142971433) false).map Grid.toRows)
private def box27031_3_gram112_left : Option (Grid 12) := box27031_3_gram112_leftRows.map Grid.ofRows
private theorem box27031_3_gram112_left_eq : splitChild? row27031Orientation.signs box27031_3_gram76_right 0 0 0 10 (-157668142971433) false = box27031_3_gram112_left := by decide +kernel

private def box27031_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram76_right 0 0 0 10 (-157668142971433) true).map Grid.toRows)
private def box27031_3_gram112_right : Option (Grid 12) := box27031_3_gram112_rightRows.map Grid.ofRows
private theorem box27031_3_gram112_right_eq : splitChild? row27031Orientation.signs box27031_3_gram76_right 0 0 0 10 (-157668142971433) true = box27031_3_gram112_right := by decide +kernel

private def box27031_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram112_left.bind (run row27031Orientation.signs 3 0xa230a410a310))).map Grid.toRows)
private def box27031_3_gram113_run0 : Option (Grid 12) := box27031_3_gram113_run0Rows.map Grid.ofRows
private theorem box27031_3_gram113_run0_eq : (box27031_3_gram112_left.bind (run row27031Orientation.signs 3 0xa230a410a310)) = box27031_3_gram113_run0 := by decide +kernel

private theorem box27031_3_gram113_run : box27031_3_gram112_left.bind (run row27031Orientation.signs 3 0xa230a410a310) = box27031_3_gram113_run0 :=
  box27031_3_gram113_run0_eq

private def box27031_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram113_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram113_left : Option (Grid 12) := box27031_3_gram113_leftRows.map Grid.ofRows
private theorem box27031_3_gram113_left_eq : splitChild? row27031Orientation.signs box27031_3_gram113_run0 0 0 0 7 (158156286363844) false = box27031_3_gram113_left := by decide +kernel

private def box27031_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram113_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram113_right : Option (Grid 12) := box27031_3_gram113_rightRows.map Grid.ofRows
private theorem box27031_3_gram113_right_eq : splitChild? row27031Orientation.signs box27031_3_gram113_run0 0 0 0 7 (158156286363844) true = box27031_3_gram113_right := by decide +kernel

private def box27031_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270))).map Grid.toRows)
private def box27031_3_gram114_run0 : Option (Grid 12) := box27031_3_gram114_run0Rows.map Grid.ofRows
private theorem box27031_3_gram114_run0_eq : (box27031_3_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270)) = box27031_3_gram114_run0 := by decide +kernel

private theorem box27031_3_gram114_run : box27031_3_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270) = box27031_3_gram114_run0 :=
  box27031_3_gram114_run0_eq

private def box27031_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram114_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram114_left : Option (Grid 12) := box27031_3_gram114_leftRows.map Grid.ofRows
private theorem box27031_3_gram114_left_eq : splitChild? row27031Orientation.signs box27031_3_gram114_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram114_left := by decide +kernel

private def box27031_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram114_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram114_right : Option (Grid 12) := box27031_3_gram114_rightRows.map Grid.ofRows
private theorem box27031_3_gram114_right_eq : splitChild? row27031Orientation.signs box27031_3_gram114_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram114_right := by decide +kernel

private def box27031_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7))).map Grid.toRows)
private def box27031_3_gram115_run0 : Option (Grid 12) := box27031_3_gram115_run0Rows.map Grid.ofRows
private theorem box27031_3_gram115_run0_eq : (box27031_3_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7)) = box27031_3_gram115_run0 := by decide +kernel

private theorem box27031_3_gram115_run : box27031_3_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7) = box27031_3_gram115_run0 :=
  box27031_3_gram115_run0_eq

def box27031_3_gram115 : Tree 12 := .close 5 0x423132402140427042a7
private theorem box27031_3_gram115_checked : box27031_3_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram115_run (by decide +kernel)

private def box27031_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540))).map Grid.toRows)
private def box27031_3_gram116_run0 : Option (Grid 12) := box27031_3_gram116_run0Rows.map Grid.ofRows
private theorem box27031_3_gram116_run0_eq : (box27031_3_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540)) = box27031_3_gram116_run0 := by decide +kernel

private theorem box27031_3_gram116_run : box27031_3_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540) = box27031_3_gram116_run0 :=
  box27031_3_gram116_run0_eq

def box27031_3_gram116 : Tree 12 := .close 4 0xa471714071a57540
private theorem box27031_3_gram116_checked : box27031_3_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram116_run (by decide +kernel)

def box27031_3_gram114 : Tree 12 := .split 7 0xa230541050a1a341a130a320a270 4 7 (-63937605559043) box27031_3_gram115 box27031_3_gram116
private theorem box27031_3_gram114_checked : box27031_3_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram114_run box27031_3_gram114_left_eq box27031_3_gram114_right_eq box27031_3_gram115_checked box27031_3_gram116_checked

private def box27031_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram113_right.bind (run row27031Orientation.signs 15 0x432132a0a23042302130a32032103240214042a7a341a431a130a320a270))).map Grid.toRows)
private def box27031_3_gram117_run0 : Option (Grid 12) := box27031_3_gram117_run0Rows.map Grid.ofRows
private theorem box27031_3_gram117_run0_eq : (box27031_3_gram113_right.bind (run row27031Orientation.signs 15 0x432132a0a23042302130a32032103240214042a7a341a431a130a320a270)) = box27031_3_gram117_run0 := by decide +kernel

private theorem box27031_3_gram117_run : box27031_3_gram113_right.bind (run row27031Orientation.signs 15 0x432132a0a23042302130a32032103240214042a7a341a431a130a320a270) = box27031_3_gram117_run0 :=
  box27031_3_gram117_run0_eq

def box27031_3_gram117 : Tree 12 := .close 15 0x432132a0a23042302130a32032103240214042a7a341a431a130a320a270
private theorem box27031_3_gram117_checked : box27031_3_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram113_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram117_run (by decide +kernel)

def box27031_3_gram113 : Tree 12 := .split 3 0xa230a410a310 0 7 (158156286363844) box27031_3_gram114 box27031_3_gram117
private theorem box27031_3_gram113_checked : box27031_3_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram113_run box27031_3_gram113_left_eq box27031_3_gram113_right_eq box27031_3_gram114_checked box27031_3_gram117_checked

private def box27031_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram112_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_3_gram118_run0 : Option (Grid 12) := box27031_3_gram118_run0Rows.map Grid.ofRows
private theorem box27031_3_gram118_run0_eq : (box27031_3_gram112_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_3_gram118_run0 := by decide +kernel

private theorem box27031_3_gram118_run : box27031_3_gram112_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_3_gram118_run0 :=
  box27031_3_gram118_run0_eq

private def box27031_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram118_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27031_3_gram118_left : Option (Grid 12) := box27031_3_gram118_leftRows.map Grid.ofRows
private theorem box27031_3_gram118_left_eq : splitChild? row27031Orientation.signs box27031_3_gram118_run0 0 0 0 7 (158156286363844) false = box27031_3_gram118_left := by decide +kernel

private def box27031_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram118_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27031_3_gram118_right : Option (Grid 12) := box27031_3_gram118_rightRows.map Grid.ofRows
private theorem box27031_3_gram118_right_eq : splitChild? row27031Orientation.signs box27031_3_gram118_run0 0 0 0 7 (158156286363844) true = box27031_3_gram118_right := by decide +kernel

private def box27031_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram118_left.bind (run row27031Orientation.signs 5 0x7120423073a032a0a270))).map Grid.toRows)
private def box27031_3_gram119_run0 : Option (Grid 12) := box27031_3_gram119_run0Rows.map Grid.ofRows
private theorem box27031_3_gram119_run0_eq : (box27031_3_gram118_left.bind (run row27031Orientation.signs 5 0x7120423073a032a0a270)) = box27031_3_gram119_run0 := by decide +kernel

private theorem box27031_3_gram119_run : box27031_3_gram118_left.bind (run row27031Orientation.signs 5 0x7120423073a032a0a270) = box27031_3_gram119_run0 :=
  box27031_3_gram119_run0_eq

private def box27031_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram119_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram119_left : Option (Grid 12) := box27031_3_gram119_leftRows.map Grid.ofRows
private theorem box27031_3_gram119_left_eq : splitChild? row27031Orientation.signs box27031_3_gram119_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram119_left := by decide +kernel

private def box27031_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram119_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram119_right : Option (Grid 12) := box27031_3_gram119_rightRows.map Grid.ofRows
private theorem box27031_3_gram119_right_eq : splitChild? row27031Orientation.signs box27031_3_gram119_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram119_right := by decide +kernel

private theorem box27031_3_gram120_run : box27031_3_gram119_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram119_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram119_left

private def box27031_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram119_left 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram120_left : Option (Grid 12) := box27031_3_gram120_leftRows.map Grid.ofRows
private theorem box27031_3_gram120_left_eq : splitChild? row27031Orientation.signs box27031_3_gram119_left 0 0 0 10 (-133869401074027) false = box27031_3_gram120_left := by decide +kernel

private def box27031_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram119_left 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram120_right : Option (Grid 12) := box27031_3_gram120_rightRows.map Grid.ofRows
private theorem box27031_3_gram120_right_eq : splitChild? row27031Orientation.signs box27031_3_gram119_left 0 0 0 10 (-133869401074027) true = box27031_3_gram120_right := by decide +kernel

private def box27031_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram120_left.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a320))).map Grid.toRows)
private def box27031_3_gram121_run0 : Option (Grid 12) := box27031_3_gram121_run0Rows.map Grid.ofRows
private theorem box27031_3_gram121_run0_eq : (box27031_3_gram120_left.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a320)) = box27031_3_gram121_run0 := by decide +kernel

private theorem box27031_3_gram121_run : box27031_3_gram120_left.bind (run row27031Orientation.signs 10 0x7042423132a04230213042a7a34132a0a470a320) = box27031_3_gram121_run0 :=
  box27031_3_gram121_run0_eq

def box27031_3_gram121 : Tree 12 := .close 10 0x7042423132a04230213042a7a34132a0a470a320
private theorem box27031_3_gram121_checked : box27031_3_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram120_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram121_run (by decide +kernel)

private def box27031_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram120_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310))).map Grid.toRows)
private def box27031_3_gram122_run0 : Option (Grid 12) := box27031_3_gram122_run0Rows.map Grid.ofRows
private theorem box27031_3_gram122_run0_eq : (box27031_3_gram120_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310)) = box27031_3_gram122_run0 := by decide +kernel

private theorem box27031_3_gram122_run : box27031_3_gram120_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310) = box27031_3_gram122_run0 :=
  box27031_3_gram122_run0_eq

def box27031_3_gram122 : Tree 12 := .close 9 0x704242314230213042a732a0a470a410a310
private theorem box27031_3_gram122_checked : box27031_3_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram122_run (by decide +kernel)

def box27031_3_gram120 : Tree 12 := .split 0 0x0 0 10 (-133869401074027) box27031_3_gram121 box27031_3_gram122
private theorem box27031_3_gram120_checked : box27031_3_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram119_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram120_run box27031_3_gram120_left_eq box27031_3_gram120_right_eq box27031_3_gram121_checked box27031_3_gram122_checked

private def box27031_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram119_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140))).map Grid.toRows)
private def box27031_3_gram123_run0 : Option (Grid 12) := box27031_3_gram123_run0Rows.map Grid.ofRows
private theorem box27031_3_gram123_run0_eq : (box27031_3_gram119_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140)) = box27031_3_gram123_run0 := by decide +kernel

private theorem box27031_3_gram123_run : box27031_3_gram119_right.bind (run row27031Orientation.signs 10 0x743173a0a34071407130742042a77341a4707140) = box27031_3_gram123_run0 :=
  box27031_3_gram123_run0_eq

def box27031_3_gram123 : Tree 12 := .close 10 0x743173a0a34071407130742042a77341a4707140
private theorem box27031_3_gram123_checked : box27031_3_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram119_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram123_run (by decide +kernel)

def box27031_3_gram119 : Tree 12 := .split 5 0x7120423073a032a0a270 4 7 (-63937605559043) box27031_3_gram120 box27031_3_gram123
private theorem box27031_3_gram119_checked : box27031_3_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram118_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram119_run box27031_3_gram119_left_eq box27031_3_gram119_right_eq box27031_3_gram120_checked box27031_3_gram123_checked

private def box27031_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_3_gram124_run0 : Option (Grid 12) := box27031_3_gram124_run0Rows.map Grid.ofRows
private theorem box27031_3_gram124_run0_eq : (box27031_3_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_3_gram124_run0 := by decide +kernel

private theorem box27031_3_gram124_run : box27031_3_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_3_gram124_run0 :=
  box27031_3_gram124_run0_eq

private def box27031_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram124_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram124_left : Option (Grid 12) := box27031_3_gram124_leftRows.map Grid.ofRows
private theorem box27031_3_gram124_left_eq : splitChild? row27031Orientation.signs box27031_3_gram124_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram124_left := by decide +kernel

private def box27031_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram124_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram124_right : Option (Grid 12) := box27031_3_gram124_rightRows.map Grid.ofRows
private theorem box27031_3_gram124_right_eq : splitChild? row27031Orientation.signs box27031_3_gram124_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram124_right := by decide +kernel

private theorem box27031_3_gram125_run : box27031_3_gram124_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram124_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram124_left

private def box27031_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram124_left 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram125_left : Option (Grid 12) := box27031_3_gram125_leftRows.map Grid.ofRows
private theorem box27031_3_gram125_left_eq : splitChild? row27031Orientation.signs box27031_3_gram124_left 0 0 0 10 (-133869401074027) false = box27031_3_gram125_left := by decide +kernel

private def box27031_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram124_left 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram125_right : Option (Grid 12) := box27031_3_gram125_rightRows.map Grid.ofRows
private theorem box27031_3_gram125_right_eq : splitChild? row27031Orientation.signs box27031_3_gram124_left 0 0 0 10 (-133869401074027) true = box27031_3_gram125_right := by decide +kernel

private def box27031_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram125_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410))).map Grid.toRows)
private def box27031_3_gram126_run0 : Option (Grid 12) := box27031_3_gram126_run0Rows.map Grid.ofRows
private theorem box27031_3_gram126_run0_eq : (box27031_3_gram125_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410)) = box27031_3_gram126_run0 := by decide +kernel

private theorem box27031_3_gram126_run : box27031_3_gram125_left.bind (run row27031Orientation.signs 5 0xa130a32073a0a270a410) = box27031_3_gram126_run0 :=
  box27031_3_gram126_run0_eq

private def box27031_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram126_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram126_left : Option (Grid 12) := box27031_3_gram126_leftRows.map Grid.ofRows
private theorem box27031_3_gram126_left_eq : splitChild? row27031Orientation.signs box27031_3_gram126_run0 0 0 0 7 (181710956565044) false = box27031_3_gram126_left := by decide +kernel

private def box27031_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram126_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram126_right : Option (Grid 12) := box27031_3_gram126_rightRows.map Grid.ofRows
private theorem box27031_3_gram126_right_eq : splitChild? row27031Orientation.signs box27031_3_gram126_run0 0 0 0 7 (181710956565044) true = box27031_3_gram126_right := by decide +kernel

private def box27031_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_3_gram127_run0 : Option (Grid 12) := box27031_3_gram127_run0Rows.map Grid.ofRows
private theorem box27031_3_gram127_run0_eq : (box27031_3_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_3_gram127_run0 := by decide +kernel

private theorem box27031_3_gram127_run : box27031_3_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_3_gram127_run0 :=
  box27031_3_gram127_run0_eq

def box27031_3_gram127 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_3_gram127_checked : box27031_3_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram126_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram127_run (by decide +kernel)

private def box27031_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram126_right.bind (run row27031Orientation.signs 6 0x40a7a074a471714071307320))).map Grid.toRows)
private def box27031_3_gram128_run0 : Option (Grid 12) := box27031_3_gram128_run0Rows.map Grid.ofRows
private theorem box27031_3_gram128_run0_eq : (box27031_3_gram126_right.bind (run row27031Orientation.signs 6 0x40a7a074a471714071307320)) = box27031_3_gram128_run0 := by decide +kernel

private theorem box27031_3_gram128_run : box27031_3_gram126_right.bind (run row27031Orientation.signs 6 0x40a7a074a471714071307320) = box27031_3_gram128_run0 :=
  box27031_3_gram128_run0_eq

def box27031_3_gram128 : Tree 12 := .close 6 0x40a7a074a471714071307320
private theorem box27031_3_gram128_checked : box27031_3_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram126_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram128_run (by decide +kernel)

def box27031_3_gram126 : Tree 12 := .split 5 0xa130a32073a0a270a410 0 7 (181710956565044) box27031_3_gram127 box27031_3_gram128
private theorem box27031_3_gram126_checked : box27031_3_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram126_run box27031_3_gram126_left_eq box27031_3_gram126_right_eq box27031_3_gram127_checked box27031_3_gram128_checked

private def box27031_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram125_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_3_gram129_run0 : Option (Grid 12) := box27031_3_gram129_run0Rows.map Grid.ofRows
private theorem box27031_3_gram129_run0_eq : (box27031_3_gram125_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_3_gram129_run0 := by decide +kernel

private theorem box27031_3_gram129_run : box27031_3_gram125_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_3_gram129_run0 :=
  box27031_3_gram129_run0_eq

private def box27031_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram129_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box27031_3_gram129_left : Option (Grid 12) := box27031_3_gram129_leftRows.map Grid.ofRows
private theorem box27031_3_gram129_left_eq : splitChild? row27031Orientation.signs box27031_3_gram129_run0 0 0 0 7 (181710956565044) false = box27031_3_gram129_left := by decide +kernel

private def box27031_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram129_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box27031_3_gram129_right : Option (Grid 12) := box27031_3_gram129_rightRows.map Grid.ofRows
private theorem box27031_3_gram129_right_eq : splitChild? row27031Orientation.signs box27031_3_gram129_run0 0 0 0 7 (181710956565044) true = box27031_3_gram129_right := by decide +kernel

private def box27031_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram129_left.bind (run row27031Orientation.signs 16 0x974292a1a97174a042a021a0a470a270a1309174a074a471a370734071407130))).map Grid.toRows)
private def box27031_3_gram130_run0 : Option (Grid 12) := box27031_3_gram130_run0Rows.map Grid.ofRows
private theorem box27031_3_gram130_run0_eq : (box27031_3_gram129_left.bind (run row27031Orientation.signs 16 0x974292a1a97174a042a021a0a470a270a1309174a074a471a370734071407130)) = box27031_3_gram130_run0 := by decide +kernel

private theorem box27031_3_gram130_run : box27031_3_gram129_left.bind (run row27031Orientation.signs 16 0x974292a1a97174a042a021a0a470a270a1309174a074a471a370734071407130) = box27031_3_gram130_run0 :=
  box27031_3_gram130_run0_eq

def box27031_3_gram130 : Tree 12 := .close 16 0x974292a1a97174a042a021a0a470a270a1309174a074a471a370734071407130
private theorem box27031_3_gram130_checked : box27031_3_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram129_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram130_run (by decide +kernel)

private def box27031_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram129_right.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a1302130917432a0a3707340714071307320))).map Grid.toRows)
private def box27031_3_gram131_run0 : Option (Grid 12) := box27031_3_gram131_run0Rows.map Grid.ofRows
private theorem box27031_3_gram131_run0_eq : (box27031_3_gram129_right.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a1302130917432a0a3707340714071307320)) = box27031_3_gram131_run0 := by decide +kernel

private theorem box27031_3_gram131_run : box27031_3_gram129_right.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a1302130917432a0a3707340714071307320) = box27031_3_gram131_run0 :=
  box27031_3_gram131_run0_eq

def box27031_3_gram131 : Tree 12 := .close 15 0x429792a1a97142a0a470a430a1302130917432a0a3707340714071307320
private theorem box27031_3_gram131_checked : box27031_3_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram131_run (by decide +kernel)

def box27031_3_gram129 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (181710956565044) box27031_3_gram130 box27031_3_gram131
private theorem box27031_3_gram129_checked : box27031_3_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram129_run box27031_3_gram129_left_eq box27031_3_gram129_right_eq box27031_3_gram130_checked box27031_3_gram131_checked

def box27031_3_gram125 : Tree 12 := .split 0 0x0 0 10 (-133869401074027) box27031_3_gram126 box27031_3_gram129
private theorem box27031_3_gram125_checked : box27031_3_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram125_run box27031_3_gram125_left_eq box27031_3_gram125_right_eq box27031_3_gram126_checked box27031_3_gram129_checked

private def box27031_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram124_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470))).map Grid.toRows)
private def box27031_3_gram132_run0 : Option (Grid 12) := box27031_3_gram132_run0Rows.map Grid.ofRows
private theorem box27031_3_gram132_run0_eq : (box27031_3_gram124_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470)) = box27031_3_gram132_run0 := by decide +kernel

private theorem box27031_3_gram132_run : box27031_3_gram124_right.bind (run row27031Orientation.signs 8 0x3241423132a04270a340214042a7a470) = box27031_3_gram132_run0 :=
  box27031_3_gram132_run0_eq

def box27031_3_gram132 : Tree 12 := .close 8 0x3241423132a04270a340214042a7a470
private theorem box27031_3_gram132_checked : box27031_3_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram132_run (by decide +kernel)

def box27031_3_gram124 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-63937605559043) box27031_3_gram125 box27031_3_gram132
private theorem box27031_3_gram124_checked : box27031_3_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram118_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram124_run box27031_3_gram124_left_eq box27031_3_gram124_right_eq box27031_3_gram125_checked box27031_3_gram132_checked

def box27031_3_gram118 : Tree 12 := .split 1 0xa410 0 7 (158156286363844) box27031_3_gram119 box27031_3_gram124
private theorem box27031_3_gram118_checked : box27031_3_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram118_run box27031_3_gram118_left_eq box27031_3_gram118_right_eq box27031_3_gram119_checked box27031_3_gram124_checked

def box27031_3_gram112 : Tree 12 := .split 0 0x0 0 10 (-157668142971433) box27031_3_gram113 box27031_3_gram118
private theorem box27031_3_gram112_checked : box27031_3_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram76_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram112_run box27031_3_gram112_left_eq box27031_3_gram112_right_eq box27031_3_gram113_checked box27031_3_gram118_checked

def box27031_3_gram76 : Tree 12 := .split 1 0x7320 4 7 (-111046945961444) box27031_3_gram77 box27031_3_gram112
theorem box27031_3_gram76_checked : box27031_3_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram76_run box27031_3_gram76_left_eq box27031_3_gram76_right_eq box27031_3_gram77_checked box27031_3_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
