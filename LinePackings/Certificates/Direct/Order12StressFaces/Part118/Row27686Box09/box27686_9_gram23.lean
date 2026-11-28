module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram23_run : box27686_9_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram22_left

private def box27686_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_left 0 0 3 7 (-35074535097991) false).map Grid.toRows)
private def box27686_9_gram23_left : Option (Grid 12) := box27686_9_gram23_leftRows.map Grid.ofRows
private theorem box27686_9_gram23_left_eq : splitChild? row27686Orientation.signs box27686_9_gram22_left 0 0 3 7 (-35074535097991) false = box27686_9_gram23_left := by decide +kernel

private def box27686_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_left 0 0 3 7 (-35074535097991) true).map Grid.toRows)
private def box27686_9_gram23_right : Option (Grid 12) := box27686_9_gram23_rightRows.map Grid.ofRows
private theorem box27686_9_gram23_right_eq : splitChild? row27686Orientation.signs box27686_9_gram22_left 0 0 3 7 (-35074535097991) true = box27686_9_gram23_right := by decide +kernel

private theorem box27686_9_gram24_run : box27686_9_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram23_left

private def box27686_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram23_left 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram24_left : Option (Grid 12) := box27686_9_gram24_leftRows.map Grid.ofRows
private theorem box27686_9_gram24_left_eq : splitChild? row27686Orientation.signs box27686_9_gram23_left 0 0 1 7 (-158837298165004) false = box27686_9_gram24_left := by decide +kernel

private def box27686_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram23_left 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram24_right : Option (Grid 12) := box27686_9_gram24_rightRows.map Grid.ofRows
private theorem box27686_9_gram24_right_eq : splitChild? row27686Orientation.signs box27686_9_gram23_left 0 0 1 7 (-158837298165004) true = box27686_9_gram24_right := by decide +kernel

private def box27686_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_9_gram25_run0 : Option (Grid 12) := box27686_9_gram25_run0Rows.map Grid.ofRows
private theorem box27686_9_gram25_run0_eq : (box27686_9_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_9_gram25_run0 := by decide +kernel

private theorem box27686_9_gram25_run : box27686_9_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_9_gram25_run0 :=
  box27686_9_gram25_run0_eq

private def box27686_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram25_run0 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram25_left : Option (Grid 12) := box27686_9_gram25_leftRows.map Grid.ofRows
private theorem box27686_9_gram25_left_eq : splitChild? row27686Orientation.signs box27686_9_gram25_run0 0 0 1 10 (65241769148657) false = box27686_9_gram25_left := by decide +kernel

private def box27686_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram25_run0 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram25_right : Option (Grid 12) := box27686_9_gram25_rightRows.map Grid.ofRows
private theorem box27686_9_gram25_right_eq : splitChild? row27686Orientation.signs box27686_9_gram25_run0 0 0 1 10 (65241769148657) true = box27686_9_gram25_right := by decide +kernel

private def box27686_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram25_left.bind (run row27686Orientation.signs 32 0x73a88793a34198319740914073a8a17487939173a471a3417341983170314031974071a49173a4714371734170314370974071a4a1744391a471734171a4a17491734391a47171a4a1749173a471703171a4a174a451))).map Grid.toRows)
private def box27686_9_gram26_run0 : Option (Grid 12) := box27686_9_gram26_run0Rows.map Grid.ofRows
private theorem box27686_9_gram26_run0_eq : (box27686_9_gram25_left.bind (run row27686Orientation.signs 32 0x73a88793a34198319740914073a8a17487939173a471a3417341983170314031974071a49173a4714371734170314370974071a4a1744391a471734171a4a17491734391a47171a4a1749173a471703171a4a174a451)) = box27686_9_gram26_run0 := by decide +kernel

private def box27686_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram26_run0.bind (run row27686Orientation.signs 11 0x73a88793a34198319740914073a8a17487939173a471))).map Grid.toRows)
private def box27686_9_gram26_run32 : Option (Grid 12) := box27686_9_gram26_run32Rows.map Grid.ofRows
private theorem box27686_9_gram26_run32_eq : (box27686_9_gram26_run0.bind (run row27686Orientation.signs 11 0x73a88793a34198319740914073a8a17487939173a471)) = box27686_9_gram26_run32 := by decide +kernel

private theorem box27686_9_gram26_run : box27686_9_gram25_left.bind (run row27686Orientation.signs 43 0x73a88793a34198319740914073a8a17487939173a471a3417341983170314031974071a49173a4714371734170314370974071a4a1744391a471734171a4a17491734391a47171a4a1749173a471703171a4a174a451) = box27686_9_gram26_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x73a88793a34198319740914073a8a17487939173a471a3417341983170314031974071a49173a4714371734170314370974071a4a1744391a471734171a4a17491734391a47171a4a1749173a471703171a4a174a451 box27686_9_gram26_run0_eq (box27686_9_gram26_run32_eq)

def box27686_9_gram26 : Tree 12 := .close 43 0x73a88793a34198319740914073a8a17487939173a471a3417341983170314031974071a49173a4714371734170314370974071a4a1744391a471734171a4a17491734391a47171a4a1749173a471703171a4a174a451
private theorem box27686_9_gram26_checked : box27686_9_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram26_run (by decide +kernel)

private theorem box27686_9_gram27_run : box27686_9_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram25_right

private def box27686_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram25_right 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram27_left : Option (Grid 12) := box27686_9_gram27_leftRows.map Grid.ofRows
private theorem box27686_9_gram27_left_eq : splitChild? row27686Orientation.signs box27686_9_gram25_right 0 0 3 7 (-59145494875108) false = box27686_9_gram27_left := by decide +kernel

private def box27686_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram25_right 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram27_right : Option (Grid 12) := box27686_9_gram27_rightRows.map Grid.ofRows
private theorem box27686_9_gram27_right_eq : splitChild? row27686Orientation.signs box27686_9_gram25_right 0 0 3 7 (-59145494875108) true = box27686_9_gram27_right := by decide +kernel

private def box27686_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram27_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a3417341983191734391a4719740713091737031))).map Grid.toRows)
private def box27686_9_gram28_run0 : Option (Grid 12) := box27686_9_gram28_run0Rows.map Grid.ofRows
private theorem box27686_9_gram28_run0_eq : (box27686_9_gram27_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a3417341983191734391a4719740713091737031)) = box27686_9_gram28_run0 := by decide +kernel

private theorem box27686_9_gram28_run : box27686_9_gram27_left.bind (run row27686Orientation.signs 16 0x73a88793983173a887939173a3417341983191734391a4719740713091737031) = box27686_9_gram28_run0 :=
  box27686_9_gram28_run0_eq

def box27686_9_gram28 : Tree 12 := .close 16 0x73a88793983173a887939173a3417341983191734391a4719740713091737031
private theorem box27686_9_gram28_checked : box27686_9_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram28_run (by decide +kernel)

private def box27686_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram27_right.bind (run row27686Orientation.signs 13 0x7130907370314031437097407130907370314031437071307031))).map Grid.toRows)
private def box27686_9_gram29_run0 : Option (Grid 12) := box27686_9_gram29_run0Rows.map Grid.ofRows
private theorem box27686_9_gram29_run0_eq : (box27686_9_gram27_right.bind (run row27686Orientation.signs 13 0x7130907370314031437097407130907370314031437071307031)) = box27686_9_gram29_run0 := by decide +kernel

private theorem box27686_9_gram29_run : box27686_9_gram27_right.bind (run row27686Orientation.signs 13 0x7130907370314031437097407130907370314031437071307031) = box27686_9_gram29_run0 :=
  box27686_9_gram29_run0_eq

private def box27686_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram29_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram29_left : Option (Grid 12) := box27686_9_gram29_leftRows.map Grid.ofRows
private theorem box27686_9_gram29_left_eq : splitChild? row27686Orientation.signs box27686_9_gram29_run0 0 0 1 10 (88640651402743) false = box27686_9_gram29_left := by decide +kernel

private def box27686_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram29_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram29_right : Option (Grid 12) := box27686_9_gram29_rightRows.map Grid.ofRows
private theorem box27686_9_gram29_right_eq : splitChild? row27686Orientation.signs box27686_9_gram29_run0 0 0 1 10 (88640651402743) true = box27686_9_gram29_right := by decide +kernel

private def box27686_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram29_left.bind (run row27686Orientation.signs 18 0x73a887939870974087a380a3a0838091a341a041403143709173a4714031437097409140))).map Grid.toRows)
private def box27686_9_gram30_run0 : Option (Grid 12) := box27686_9_gram30_run0Rows.map Grid.ofRows
private theorem box27686_9_gram30_run0_eq : (box27686_9_gram29_left.bind (run row27686Orientation.signs 18 0x73a887939870974087a380a3a0838091a341a041403143709173a4714031437097409140)) = box27686_9_gram30_run0 := by decide +kernel

private theorem box27686_9_gram30_run : box27686_9_gram29_left.bind (run row27686Orientation.signs 18 0x73a887939870974087a380a3a0838091a341a041403143709173a4714031437097409140) = box27686_9_gram30_run0 :=
  box27686_9_gram30_run0_eq

def box27686_9_gram30 : Tree 12 := .close 18 0x73a887939870974087a380a3a0838091a341a041403143709173a4714031437097409140
private theorem box27686_9_gram30_checked : box27686_9_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram30_run (by decide +kernel)

private def box27686_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram29_right.bind (run row27686Orientation.signs 12 0x73a8879373a88793987087a380a38091a341a0419173a471))).map Grid.toRows)
private def box27686_9_gram31_run0 : Option (Grid 12) := box27686_9_gram31_run0Rows.map Grid.ofRows
private theorem box27686_9_gram31_run0_eq : (box27686_9_gram29_right.bind (run row27686Orientation.signs 12 0x73a8879373a88793987087a380a38091a341a0419173a471)) = box27686_9_gram31_run0 := by decide +kernel

private theorem box27686_9_gram31_run : box27686_9_gram29_right.bind (run row27686Orientation.signs 12 0x73a8879373a88793987087a380a38091a341a0419173a471) = box27686_9_gram31_run0 :=
  box27686_9_gram31_run0_eq

def box27686_9_gram31 : Tree 12 := .close 12 0x73a8879373a88793987087a380a38091a341a0419173a471
private theorem box27686_9_gram31_checked : box27686_9_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram31_run (by decide +kernel)

def box27686_9_gram29 : Tree 12 := .split 13 0x7130907370314031437097407130907370314031437071307031 1 10 (88640651402743) box27686_9_gram30 box27686_9_gram31
private theorem box27686_9_gram29_checked : box27686_9_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram29_run box27686_9_gram29_left_eq box27686_9_gram29_right_eq box27686_9_gram30_checked box27686_9_gram31_checked

def box27686_9_gram27 : Tree 12 := .split 0 0x0 3 7 (-59145494875108) box27686_9_gram28 box27686_9_gram29
private theorem box27686_9_gram27_checked : box27686_9_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram27_run box27686_9_gram27_left_eq box27686_9_gram27_right_eq box27686_9_gram28_checked box27686_9_gram29_checked

def box27686_9_gram25 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (65241769148657) box27686_9_gram26 box27686_9_gram27
private theorem box27686_9_gram25_checked : box27686_9_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram25_run box27686_9_gram25_left_eq box27686_9_gram25_right_eq box27686_9_gram26_checked box27686_9_gram27_checked

private def box27686_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram24_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_9_gram32_run0 : Option (Grid 12) := box27686_9_gram32_run0Rows.map Grid.ofRows
private theorem box27686_9_gram32_run0_eq : (box27686_9_gram24_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_9_gram32_run0 := by decide +kernel

private theorem box27686_9_gram32_run : box27686_9_gram24_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_9_gram32_run0 :=
  box27686_9_gram32_run0_eq

private def box27686_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram32_run0 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram32_left : Option (Grid 12) := box27686_9_gram32_leftRows.map Grid.ofRows
private theorem box27686_9_gram32_left_eq : splitChild? row27686Orientation.signs box27686_9_gram32_run0 0 0 1 10 (65241769148657) false = box27686_9_gram32_left := by decide +kernel

private def box27686_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram32_run0 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram32_right : Option (Grid 12) := box27686_9_gram32_rightRows.map Grid.ofRows
private theorem box27686_9_gram32_right_eq : splitChild? row27686Orientation.signs box27686_9_gram32_run0 0 0 1 10 (65241769148657) true = box27686_9_gram32_right := by decide +kernel

private def box27686_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_9_gram33_run0 : Option (Grid 12) := box27686_9_gram33_run0Rows.map Grid.ofRows
private theorem box27686_9_gram33_run0_eq : (box27686_9_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_9_gram33_run0 := by decide +kernel

private theorem box27686_9_gram33_run : box27686_9_gram32_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_9_gram33_run0 :=
  box27686_9_gram33_run0_eq

private def box27686_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram33_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram33_left : Option (Grid 12) := box27686_9_gram33_leftRows.map Grid.ofRows
private theorem box27686_9_gram33_left_eq : splitChild? row27686Orientation.signs box27686_9_gram33_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram33_left := by decide +kernel

private def box27686_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram33_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram33_right : Option (Grid 12) := box27686_9_gram33_rightRows.map Grid.ofRows
private theorem box27686_9_gram33_right_eq : splitChild? row27686Orientation.signs box27686_9_gram33_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram33_right := by decide +kernel

private def box27686_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram33_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375))).map Grid.toRows)
private def box27686_9_gram34_run0 : Option (Grid 12) := box27686_9_gram34_run0Rows.map Grid.ofRows
private theorem box27686_9_gram34_run0_eq : (box27686_9_gram33_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375)) = box27686_9_gram34_run0 := by decide +kernel

private theorem box27686_9_gram34_run : box27686_9_gram33_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375) = box27686_9_gram34_run0 :=
  box27686_9_gram34_run0_eq

def box27686_9_gram34 : Tree 12 := .close 6 0x734143919174973173414375
private theorem box27686_9_gram34_checked : box27686_9_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram34_run (by decide +kernel)

private theorem box27686_9_gram35_run : box27686_9_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram33_right

private def box27686_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram33_right 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram35_left : Option (Grid 12) := box27686_9_gram35_leftRows.map Grid.ofRows
private theorem box27686_9_gram35_left_eq : splitChild? row27686Orientation.signs box27686_9_gram33_right 0 0 1 7 (-135438415910918) false = box27686_9_gram35_left := by decide +kernel

private def box27686_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram33_right 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram35_right : Option (Grid 12) := box27686_9_gram35_rightRows.map Grid.ofRows
private theorem box27686_9_gram35_right_eq : splitChild? row27686Orientation.signs box27686_9_gram33_right 0 0 1 7 (-135438415910918) true = box27686_9_gram35_right := by decide +kernel

private def box27686_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram35_left.bind (run row27686Orientation.signs 22 0x91a891a781a7a19787a38793a98391739743a971a34173419831a974917343719740437575a1a47197417031))).map Grid.toRows)
private def box27686_9_gram36_run0 : Option (Grid 12) := box27686_9_gram36_run0Rows.map Grid.ofRows
private theorem box27686_9_gram36_run0_eq : (box27686_9_gram35_left.bind (run row27686Orientation.signs 22 0x91a891a781a7a19787a38793a98391739743a971a34173419831a974917343719740437575a1a47197417031)) = box27686_9_gram36_run0 := by decide +kernel

private theorem box27686_9_gram36_run : box27686_9_gram35_left.bind (run row27686Orientation.signs 22 0x91a891a781a7a19787a38793a98391739743a971a34173419831a974917343719740437575a1a47197417031) = box27686_9_gram36_run0 :=
  box27686_9_gram36_run0_eq

def box27686_9_gram36 : Tree 12 := .close 22 0x91a891a781a7a19787a38793a98391739743a971a34173419831a974917343719740437575a1a47197417031
private theorem box27686_9_gram36_checked : box27686_9_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram36_run (by decide +kernel)

private def box27686_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371))).map Grid.toRows)
private def box27686_9_gram37_run0 : Option (Grid 12) := box27686_9_gram37_run0Rows.map Grid.ofRows
private theorem box27686_9_gram37_run0_eq : (box27686_9_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371)) = box27686_9_gram37_run0 := by decide +kernel

private theorem box27686_9_gram37_run : box27686_9_gram35_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371) = box27686_9_gram37_run0 :=
  box27686_9_gram37_run0_eq

def box27686_9_gram37 : Tree 12 := .close 5 0x4173437143a7a471a371
private theorem box27686_9_gram37_checked : box27686_9_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram37_run (by decide +kernel)

def box27686_9_gram35 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram36 box27686_9_gram37
private theorem box27686_9_gram35_checked : box27686_9_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram35_run box27686_9_gram35_left_eq box27686_9_gram35_right_eq box27686_9_gram36_checked box27686_9_gram37_checked

def box27686_9_gram33 : Tree 12 := .split 2 0x75a154a1 3 7 (-59145494875108) box27686_9_gram34 box27686_9_gram35
private theorem box27686_9_gram33_checked : box27686_9_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram33_run box27686_9_gram33_left_eq box27686_9_gram33_right_eq box27686_9_gram34_checked box27686_9_gram35_checked

private def box27686_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_9_gram38_run0 : Option (Grid 12) := box27686_9_gram38_run0Rows.map Grid.ofRows
private theorem box27686_9_gram38_run0_eq : (box27686_9_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_9_gram38_run0 := by decide +kernel

private theorem box27686_9_gram38_run : box27686_9_gram32_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_9_gram38_run0 :=
  box27686_9_gram38_run0_eq

private def box27686_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram38_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram38_left : Option (Grid 12) := box27686_9_gram38_leftRows.map Grid.ofRows
private theorem box27686_9_gram38_left_eq : splitChild? row27686Orientation.signs box27686_9_gram38_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram38_left := by decide +kernel

private def box27686_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram38_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram38_right : Option (Grid 12) := box27686_9_gram38_rightRows.map Grid.ofRows
private theorem box27686_9_gram38_right_eq : splitChild? row27686Orientation.signs box27686_9_gram38_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram38_right := by decide +kernel

private def box27686_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram38_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375))).map Grid.toRows)
private def box27686_9_gram39_run0 : Option (Grid 12) := box27686_9_gram39_run0Rows.map Grid.ofRows
private theorem box27686_9_gram39_run0_eq : (box27686_9_gram38_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375)) = box27686_9_gram39_run0 := by decide +kernel

private theorem box27686_9_gram39_run : box27686_9_gram38_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375) = box27686_9_gram39_run0 :=
  box27686_9_gram39_run0_eq

def box27686_9_gram39 : Tree 12 := .close 6 0x734143919174973173414375
private theorem box27686_9_gram39_checked : box27686_9_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram39_run (by decide +kernel)

private theorem box27686_9_gram40_run : box27686_9_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram38_right

private def box27686_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram38_right 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram40_left : Option (Grid 12) := box27686_9_gram40_leftRows.map Grid.ofRows
private theorem box27686_9_gram40_left_eq : splitChild? row27686Orientation.signs box27686_9_gram38_right 0 0 1 7 (-135438415910918) false = box27686_9_gram40_left := by decide +kernel

private def box27686_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram38_right 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram40_right : Option (Grid 12) := box27686_9_gram40_rightRows.map Grid.ofRows
private theorem box27686_9_gram40_right_eq : splitChild? row27686Orientation.signs box27686_9_gram38_right 0 0 1 7 (-135438415910918) true = box27686_9_gram40_right := by decide +kernel

private def box27686_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram40_left.bind (run row27686Orientation.signs 11 0x73a88793a3419831917343719740437575a197417031))).map Grid.toRows)
private def box27686_9_gram41_run0 : Option (Grid 12) := box27686_9_gram41_run0Rows.map Grid.ofRows
private theorem box27686_9_gram41_run0_eq : (box27686_9_gram40_left.bind (run row27686Orientation.signs 11 0x73a88793a3419831917343719740437575a197417031)) = box27686_9_gram41_run0 := by decide +kernel

private theorem box27686_9_gram41_run : box27686_9_gram40_left.bind (run row27686Orientation.signs 11 0x73a88793a3419831917343719740437575a197417031) = box27686_9_gram41_run0 :=
  box27686_9_gram41_run0_eq

def box27686_9_gram41 : Tree 12 := .close 11 0x73a88793a3419831917343719740437575a197417031
private theorem box27686_9_gram41_checked : box27686_9_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram41_run (by decide +kernel)

private def box27686_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram40_right.bind (run row27686Orientation.signs 5 0x714343717341437575a1))).map Grid.toRows)
private def box27686_9_gram42_run0 : Option (Grid 12) := box27686_9_gram42_run0Rows.map Grid.ofRows
private theorem box27686_9_gram42_run0_eq : (box27686_9_gram40_right.bind (run row27686Orientation.signs 5 0x714343717341437575a1)) = box27686_9_gram42_run0 := by decide +kernel

private theorem box27686_9_gram42_run : box27686_9_gram40_right.bind (run row27686Orientation.signs 5 0x714343717341437575a1) = box27686_9_gram42_run0 :=
  box27686_9_gram42_run0_eq

def box27686_9_gram42 : Tree 12 := .close 5 0x714343717341437575a1
private theorem box27686_9_gram42_checked : box27686_9_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram42_run (by decide +kernel)

def box27686_9_gram40 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram41 box27686_9_gram42
private theorem box27686_9_gram40_checked : box27686_9_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram40_run box27686_9_gram40_left_eq box27686_9_gram40_right_eq box27686_9_gram41_checked box27686_9_gram42_checked

def box27686_9_gram38 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-59145494875108) box27686_9_gram39 box27686_9_gram40
private theorem box27686_9_gram38_checked : box27686_9_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram38_run box27686_9_gram38_left_eq box27686_9_gram38_right_eq box27686_9_gram39_checked box27686_9_gram40_checked

def box27686_9_gram32 : Tree 12 := .split 1 0x5471 1 10 (65241769148657) box27686_9_gram33 box27686_9_gram38
private theorem box27686_9_gram32_checked : box27686_9_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram32_run box27686_9_gram32_left_eq box27686_9_gram32_right_eq box27686_9_gram33_checked box27686_9_gram38_checked

def box27686_9_gram24 : Tree 12 := .split 0 0x0 1 7 (-158837298165004) box27686_9_gram25 box27686_9_gram32
private theorem box27686_9_gram24_checked : box27686_9_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram24_run box27686_9_gram24_left_eq box27686_9_gram24_right_eq box27686_9_gram25_checked box27686_9_gram32_checked

private theorem box27686_9_gram43_run : box27686_9_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram23_right

private def box27686_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram23_right 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram43_left : Option (Grid 12) := box27686_9_gram43_leftRows.map Grid.ofRows
private theorem box27686_9_gram43_left_eq : splitChild? row27686Orientation.signs box27686_9_gram23_right 0 0 1 7 (-158837298165004) false = box27686_9_gram43_left := by decide +kernel

private def box27686_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram23_right 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram43_right : Option (Grid 12) := box27686_9_gram43_rightRows.map Grid.ofRows
private theorem box27686_9_gram43_right_eq : splitChild? row27686Orientation.signs box27686_9_gram23_right 0 0 1 7 (-158837298165004) true = box27686_9_gram43_right := by decide +kernel

private def box27686_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram43_left.bind (run row27686Orientation.signs 10 0x60219230213032102130321021a7547132717531))).map Grid.toRows)
private def box27686_9_gram44_run0 : Option (Grid 12) := box27686_9_gram44_run0Rows.map Grid.ofRows
private theorem box27686_9_gram44_run0_eq : (box27686_9_gram43_left.bind (run row27686Orientation.signs 10 0x60219230213032102130321021a7547132717531)) = box27686_9_gram44_run0 := by decide +kernel

private theorem box27686_9_gram44_run : box27686_9_gram43_left.bind (run row27686Orientation.signs 10 0x60219230213032102130321021a7547132717531) = box27686_9_gram44_run0 :=
  box27686_9_gram44_run0_eq

private def box27686_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram44_run0 0 0 1 10 (65371569101174) false).map Grid.toRows)
private def box27686_9_gram44_left : Option (Grid 12) := box27686_9_gram44_leftRows.map Grid.ofRows
private theorem box27686_9_gram44_left_eq : splitChild? row27686Orientation.signs box27686_9_gram44_run0 0 0 1 10 (65371569101174) false = box27686_9_gram44_left := by decide +kernel

private def box27686_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram44_run0 0 0 1 10 (65371569101174) true).map Grid.toRows)
private def box27686_9_gram44_right : Option (Grid 12) := box27686_9_gram44_rightRows.map Grid.ofRows
private theorem box27686_9_gram44_right_eq : splitChild? row27686Orientation.signs box27686_9_gram44_run0 0 0 1 10 (65371569101174) true = box27686_9_gram44_right := by decide +kernel

private def box27686_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram44_left.bind (run row27686Orientation.signs 32 0x703152a771a4a17490736073765375a1a47163709740639771a4a174967390736073765375a1a471a27163709740639771a4a174967390736073765375a1a4717031974071a4a174a471703171a4a1746352a471632052a771a475a1a271a451))).map Grid.toRows)
private def box27686_9_gram45_run0 : Option (Grid 12) := box27686_9_gram45_run0Rows.map Grid.ofRows
private theorem box27686_9_gram45_run0_eq : (box27686_9_gram44_left.bind (run row27686Orientation.signs 32 0x703152a771a4a17490736073765375a1a47163709740639771a4a174967390736073765375a1a471a27163709740639771a4a174967390736073765375a1a4717031974071a4a174a471703171a4a1746352a471632052a771a475a1a271a451)) = box27686_9_gram45_run0 := by decide +kernel

private def box27686_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram45_run0.bind (run row27686Orientation.signs 16 0x703152a771a4a17490736073765375a1a47163709740639771a4a17496739073))).map Grid.toRows)
private def box27686_9_gram45_run32 : Option (Grid 12) := box27686_9_gram45_run32Rows.map Grid.ofRows
private theorem box27686_9_gram45_run32_eq : (box27686_9_gram45_run0.bind (run row27686Orientation.signs 16 0x703152a771a4a17490736073765375a1a47163709740639771a4a17496739073)) = box27686_9_gram45_run32 := by decide +kernel

private theorem box27686_9_gram45_run : box27686_9_gram44_left.bind (run row27686Orientation.signs 48 0x703152a771a4a17490736073765375a1a47163709740639771a4a174967390736073765375a1a471a27163709740639771a4a174967390736073765375a1a4717031974071a4a174a471703171a4a1746352a471632052a771a475a1a271a451) = box27686_9_gram45_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x703152a771a4a17490736073765375a1a47163709740639771a4a174967390736073765375a1a471a27163709740639771a4a174967390736073765375a1a4717031974071a4a174a471703171a4a1746352a471632052a771a475a1a271a451 box27686_9_gram45_run0_eq (box27686_9_gram45_run32_eq)

private def box27686_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram45_run32 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram45_left : Option (Grid 12) := box27686_9_gram45_leftRows.map Grid.ofRows
private theorem box27686_9_gram45_left_eq : splitChild? row27686Orientation.signs box27686_9_gram45_run32 0 0 3 7 (-11003575320874) false = box27686_9_gram45_left := by decide +kernel

private def box27686_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram45_run32 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram45_right : Option (Grid 12) := box27686_9_gram45_rightRows.map Grid.ofRows
private theorem box27686_9_gram45_right_eq : splitChild? row27686Orientation.signs box27686_9_gram45_run32 0 0 3 7 (-11003575320874) true = box27686_9_gram45_right := by decide +kernel

private def box27686_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram45_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_9_gram46_run0 : Option (Grid 12) := box27686_9_gram46_run0Rows.map Grid.ofRows
private theorem box27686_9_gram46_run0_eq : (box27686_9_gram45_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_9_gram46_run0 := by decide +kernel

private theorem box27686_9_gram46_run : box27686_9_gram45_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_9_gram46_run0 :=
  box27686_9_gram46_run0_eq

private def box27686_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram46_run0 0 0 1 10 (43552962324893) false).map Grid.toRows)
private def box27686_9_gram46_left : Option (Grid 12) := box27686_9_gram46_leftRows.map Grid.ofRows
private theorem box27686_9_gram46_left_eq : splitChild? row27686Orientation.signs box27686_9_gram46_run0 0 0 1 10 (43552962324893) false = box27686_9_gram46_left := by decide +kernel

private def box27686_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram46_run0 0 0 1 10 (43552962324893) true).map Grid.toRows)
private def box27686_9_gram46_right : Option (Grid 12) := box27686_9_gram46_rightRows.map Grid.ofRows
private theorem box27686_9_gram46_right_eq : splitChild? row27686Orientation.signs box27686_9_gram46_run0 0 0 1 10 (43552962324893) true = box27686_9_gram46_right := by decide +kernel

private def box27686_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_9_gram47_run0 : Option (Grid 12) := box27686_9_gram47_run0Rows.map Grid.ofRows
private theorem box27686_9_gram47_run0_eq : (box27686_9_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_9_gram47_run0 := by decide +kernel

private theorem box27686_9_gram47_run : box27686_9_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_9_gram47_run0 :=
  box27686_9_gram47_run0_eq

def box27686_9_gram47 : Tree 12 := .close 2 0x705275a1
private theorem box27686_9_gram47_checked : box27686_9_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram47_run (by decide +kernel)

private def box27686_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram46_right.bind (run row27686Orientation.signs 17 0x91a791a49174a98391739870974087a380a39073a071a341a041703171a4a974a471))).map Grid.toRows)
private def box27686_9_gram48_run0 : Option (Grid 12) := box27686_9_gram48_run0Rows.map Grid.ofRows
private theorem box27686_9_gram48_run0_eq : (box27686_9_gram46_right.bind (run row27686Orientation.signs 17 0x91a791a49174a98391739870974087a380a39073a071a341a041703171a4a974a471)) = box27686_9_gram48_run0 := by decide +kernel

private theorem box27686_9_gram48_run : box27686_9_gram46_right.bind (run row27686Orientation.signs 17 0x91a791a49174a98391739870974087a380a39073a071a341a041703171a4a974a471) = box27686_9_gram48_run0 :=
  box27686_9_gram48_run0_eq

def box27686_9_gram48 : Tree 12 := .close 17 0x91a791a49174a98391739870974087a380a39073a071a341a041703171a4a974a471
private theorem box27686_9_gram48_checked : box27686_9_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram48_run (by decide +kernel)

def box27686_9_gram46 : Tree 12 := .split 2 0x43707031 1 10 (43552962324893) box27686_9_gram47 box27686_9_gram48
private theorem box27686_9_gram46_checked : box27686_9_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram46_run box27686_9_gram46_left_eq box27686_9_gram46_right_eq box27686_9_gram47_checked box27686_9_gram48_checked

private def box27686_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram45_right.bind (run row27686Orientation.signs 32 0x21a882a787939863826386a1a271a251a6219670974071302130632032106397a1749673617321739073607376536352615275a1a471a27132717031637097407130))).map Grid.toRows)
private def box27686_9_gram49_run0 : Option (Grid 12) := box27686_9_gram49_run0Rows.map Grid.ofRows
private theorem box27686_9_gram49_run0_eq : (box27686_9_gram45_right.bind (run row27686Orientation.signs 32 0x21a882a787939863826386a1a271a251a6219670974071302130632032106397a1749673617321739073607376536352615275a1a471a27132717031637097407130)) = box27686_9_gram49_run0 := by decide +kernel

private def box27686_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram49_run0.bind (run row27686Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box27686_9_gram49_run32 : Option (Grid 12) := box27686_9_gram49_run32Rows.map Grid.ofRows
private theorem box27686_9_gram49_run32_eq : (box27686_9_gram49_run0.bind (run row27686Orientation.signs 1 0x21a8)) = box27686_9_gram49_run32 := by decide +kernel

private theorem box27686_9_gram49_run : box27686_9_gram45_right.bind (run row27686Orientation.signs 33 0x21a882a787939863826386a1a271a251a6219670974071302130632032106397a1749673617321739073607376536352615275a1a471a27132717031637097407130) = box27686_9_gram49_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21a882a787939863826386a1a271a251a6219670974071302130632032106397a1749673617321739073607376536352615275a1a471a27132717031637097407130 box27686_9_gram49_run0_eq (box27686_9_gram49_run32_eq)

def box27686_9_gram49 : Tree 12 := .close 33 0x21a882a787939863826386a1a271a251a6219670974071302130632032106397a1749673617321739073607376536352615275a1a471a27132717031637097407130
private theorem box27686_9_gram49_checked : box27686_9_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram49_run (by decide +kernel)

def box27686_9_gram45 : Tree 12 := .split 48 0x703152a771a4a17490736073765375a1a47163709740639771a4a174967390736073765375a1a471a27163709740639771a4a174967390736073765375a1a4717031974071a4a174a471703171a4a1746352a471632052a771a475a1a271a451 3 7 (-11003575320874) box27686_9_gram46 box27686_9_gram49
private theorem box27686_9_gram45_checked : box27686_9_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram45_run box27686_9_gram45_left_eq box27686_9_gram45_right_eq box27686_9_gram46_checked box27686_9_gram49_checked

private theorem box27686_9_gram50_run : box27686_9_gram44_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram44_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram44_right

private def box27686_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram44_right 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram50_left : Option (Grid 12) := box27686_9_gram50_leftRows.map Grid.ofRows
private theorem box27686_9_gram50_left_eq : splitChild? row27686Orientation.signs box27686_9_gram44_right 0 0 3 7 (-11003575320874) false = box27686_9_gram50_left := by decide +kernel

private def box27686_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram44_right 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram50_right : Option (Grid 12) := box27686_9_gram50_rightRows.map Grid.ofRows
private theorem box27686_9_gram50_right_eq : splitChild? row27686Orientation.signs box27686_9_gram44_right 0 0 3 7 (-11003575320874) true = box27686_9_gram50_right := by decide +kernel

private def box27686_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram50_left.bind (run row27686Orientation.signs 10 0xa471437097409073703197407130703171307031))).map Grid.toRows)
private def box27686_9_gram51_run0 : Option (Grid 12) := box27686_9_gram51_run0Rows.map Grid.ofRows
private theorem box27686_9_gram51_run0_eq : (box27686_9_gram50_left.bind (run row27686Orientation.signs 10 0xa471437097409073703197407130703171307031)) = box27686_9_gram51_run0 := by decide +kernel

private theorem box27686_9_gram51_run : box27686_9_gram50_left.bind (run row27686Orientation.signs 10 0xa471437097409073703197407130703171307031) = box27686_9_gram51_run0 :=
  box27686_9_gram51_run0_eq

private def box27686_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram51_run0 0 0 1 10 (88705551379002) false).map Grid.toRows)
private def box27686_9_gram51_left : Option (Grid 12) := box27686_9_gram51_leftRows.map Grid.ofRows
private theorem box27686_9_gram51_left_eq : splitChild? row27686Orientation.signs box27686_9_gram51_run0 0 0 1 10 (88705551379002) false = box27686_9_gram51_left := by decide +kernel

private def box27686_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram51_run0 0 0 1 10 (88705551379002) true).map Grid.toRows)
private def box27686_9_gram51_right : Option (Grid 12) := box27686_9_gram51_rightRows.map Grid.ofRows
private theorem box27686_9_gram51_right_eq : splitChild? row27686Orientation.signs box27686_9_gram51_run0 0 0 1 10 (88705551379002) true = box27686_9_gram51_right := by decide +kernel

private def box27686_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram51_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a341))).map Grid.toRows)
private def box27686_9_gram52_run0 : Option (Grid 12) := box27686_9_gram52_run0Rows.map Grid.ofRows
private theorem box27686_9_gram52_run0_eq : (box27686_9_gram51_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a341)) = box27686_9_gram52_run0 := by decide +kernel

private theorem box27686_9_gram52_run : box27686_9_gram51_left.bind (run row27686Orientation.signs 5 0x73a88793987087a3a341) = box27686_9_gram52_run0 :=
  box27686_9_gram52_run0_eq

def box27686_9_gram52 : Tree 12 := .close 5 0x73a88793987087a3a341
private theorem box27686_9_gram52_checked : box27686_9_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram52_run (by decide +kernel)

private def box27686_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_9_gram53_run0 : Option (Grid 12) := box27686_9_gram53_run0Rows.map Grid.ofRows
private theorem box27686_9_gram53_run0_eq : (box27686_9_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471)) = box27686_9_gram53_run0 := by decide +kernel

private theorem box27686_9_gram53_run : box27686_9_gram51_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471) = box27686_9_gram53_run0 :=
  box27686_9_gram53_run0_eq

def box27686_9_gram53 : Tree 12 := .close 8 0x73a88793987087a380a3a341a041a471
private theorem box27686_9_gram53_checked : box27686_9_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram53_run (by decide +kernel)

def box27686_9_gram51 : Tree 12 := .split 10 0xa471437097409073703197407130703171307031 1 10 (88705551379002) box27686_9_gram52 box27686_9_gram53
private theorem box27686_9_gram51_checked : box27686_9_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram51_run box27686_9_gram51_left_eq box27686_9_gram51_right_eq box27686_9_gram52_checked box27686_9_gram53_checked

private def box27686_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram50_right.bind (run row27686Orientation.signs 32 0x73a88793a372a2713271982171302130321073a887939273a34198217321437097402130321082a7917492739173a47170317321974071302130321021303210907370319740713021303210217332717031))).map Grid.toRows)
private def box27686_9_gram54_run0 : Option (Grid 12) := box27686_9_gram54_run0Rows.map Grid.ofRows
private theorem box27686_9_gram54_run0_eq : (box27686_9_gram50_right.bind (run row27686Orientation.signs 32 0x73a88793a372a2713271982171302130321073a887939273a34198217321437097402130321082a7917492739173a47170317321974071302130321021303210907370319740713021303210217332717031)) = box27686_9_gram54_run0 := by decide +kernel

private def box27686_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram54_run0.bind (run row27686Orientation.signs 9 0x73a88793a372a27132719821713021303210))).map Grid.toRows)
private def box27686_9_gram54_run32 : Option (Grid 12) := box27686_9_gram54_run32Rows.map Grid.ofRows
private theorem box27686_9_gram54_run32_eq : (box27686_9_gram54_run0.bind (run row27686Orientation.signs 9 0x73a88793a372a27132719821713021303210)) = box27686_9_gram54_run32 := by decide +kernel

private theorem box27686_9_gram54_run : box27686_9_gram50_right.bind (run row27686Orientation.signs 41 0x73a88793a372a2713271982171302130321073a887939273a34198217321437097402130321082a7917492739173a47170317321974071302130321021303210907370319740713021303210217332717031) = box27686_9_gram54_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x73a88793a372a2713271982171302130321073a887939273a34198217321437097402130321082a7917492739173a47170317321974071302130321021303210907370319740713021303210217332717031 box27686_9_gram54_run0_eq (box27686_9_gram54_run32_eq)

def box27686_9_gram54 : Tree 12 := .close 41 0x73a88793a372a2713271982171302130321073a887939273a34198217321437097402130321082a7917492739173a47170317321974071302130321021303210907370319740713021303210217332717031
private theorem box27686_9_gram54_checked : box27686_9_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram54_run (by decide +kernel)

def box27686_9_gram50 : Tree 12 := .split 0 0x0 3 7 (-11003575320874) box27686_9_gram51 box27686_9_gram54
private theorem box27686_9_gram50_checked : box27686_9_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram50_run box27686_9_gram50_left_eq box27686_9_gram50_right_eq box27686_9_gram51_checked box27686_9_gram54_checked

def box27686_9_gram44 : Tree 12 := .split 10 0x60219230213032102130321021a7547132717531 1 10 (65371569101174) box27686_9_gram45 box27686_9_gram50
private theorem box27686_9_gram44_checked : box27686_9_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram44_run box27686_9_gram44_left_eq box27686_9_gram44_right_eq box27686_9_gram45_checked box27686_9_gram50_checked

private theorem box27686_9_gram55_run : box27686_9_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram43_right

private def box27686_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram43_right 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram55_left : Option (Grid 12) := box27686_9_gram55_leftRows.map Grid.ofRows
private theorem box27686_9_gram55_left_eq : splitChild? row27686Orientation.signs box27686_9_gram43_right 0 0 1 10 (65241769148657) false = box27686_9_gram55_left := by decide +kernel

private def box27686_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram43_right 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram55_right : Option (Grid 12) := box27686_9_gram55_rightRows.map Grid.ofRows
private theorem box27686_9_gram55_right_eq : splitChild? row27686Orientation.signs box27686_9_gram43_right 0 0 1 10 (65241769148657) true = box27686_9_gram55_right := by decide +kernel

private theorem box27686_9_gram56_run : box27686_9_gram55_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram55_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram55_left

private def box27686_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram55_left 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram56_left : Option (Grid 12) := box27686_9_gram56_leftRows.map Grid.ofRows
private theorem box27686_9_gram56_left_eq : splitChild? row27686Orientation.signs box27686_9_gram55_left 0 0 3 7 (-11003575320874) false = box27686_9_gram56_left := by decide +kernel

private def box27686_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram55_left 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram56_right : Option (Grid 12) := box27686_9_gram56_rightRows.map Grid.ofRows
private theorem box27686_9_gram56_right_eq : splitChild? row27686Orientation.signs box27686_9_gram55_left 0 0 3 7 (-11003575320874) true = box27686_9_gram56_right := by decide +kernel

private theorem box27686_9_gram57_run : box27686_9_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram56_left

private def box27686_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram56_left 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram57_left : Option (Grid 12) := box27686_9_gram57_leftRows.map Grid.ofRows
private theorem box27686_9_gram57_left_eq : splitChild? row27686Orientation.signs box27686_9_gram56_left 0 0 1 7 (-135438415910918) false = box27686_9_gram57_left := by decide +kernel

private def box27686_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram56_left 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram57_right : Option (Grid 12) := box27686_9_gram57_rightRows.map Grid.ofRows
private theorem box27686_9_gram57_right_eq : splitChild? row27686Orientation.signs box27686_9_gram56_left 0 0 1 7 (-135438415910918) true = box27686_9_gram57_right := by decide +kernel

private def box27686_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_9_gram58_run0 : Option (Grid 12) := box27686_9_gram58_run0Rows.map Grid.ofRows
private theorem box27686_9_gram58_run0_eq : (box27686_9_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_9_gram58_run0 := by decide +kernel

private theorem box27686_9_gram58_run : box27686_9_gram57_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_9_gram58_run0 :=
  box27686_9_gram58_run0_eq

def box27686_9_gram58 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_9_gram58_checked : box27686_9_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram58_run (by decide +kernel)

private def box27686_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_9_gram59_run0 : Option (Grid 12) := box27686_9_gram59_run0Rows.map Grid.ofRows
private theorem box27686_9_gram59_run0_eq : (box27686_9_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_9_gram59_run0 := by decide +kernel

private theorem box27686_9_gram59_run : box27686_9_gram57_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_9_gram59_run0 :=
  box27686_9_gram59_run0_eq

def box27686_9_gram59 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_9_gram59_checked : box27686_9_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram59_run (by decide +kernel)

def box27686_9_gram57 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram58 box27686_9_gram59
private theorem box27686_9_gram57_checked : box27686_9_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram57_run box27686_9_gram57_left_eq box27686_9_gram57_right_eq box27686_9_gram58_checked box27686_9_gram59_checked

private theorem box27686_9_gram60_run : box27686_9_gram56_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram56_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram56_right

private def box27686_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram56_right 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram60_left : Option (Grid 12) := box27686_9_gram60_leftRows.map Grid.ofRows
private theorem box27686_9_gram60_left_eq : splitChild? row27686Orientation.signs box27686_9_gram56_right 0 0 1 7 (-135438415910918) false = box27686_9_gram60_left := by decide +kernel

private def box27686_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram56_right 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram60_right : Option (Grid 12) := box27686_9_gram60_rightRows.map Grid.ofRows
private theorem box27686_9_gram60_right_eq : splitChild? row27686Orientation.signs box27686_9_gram56_right 0 0 1 7 (-135438415910918) true = box27686_9_gram60_right := by decide +kernel

private def box27686_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram60_left.bind (run row27686Orientation.signs 9 0x43714370974091749173a471547197417031))).map Grid.toRows)
private def box27686_9_gram61_run0 : Option (Grid 12) := box27686_9_gram61_run0Rows.map Grid.ofRows
private theorem box27686_9_gram61_run0_eq : (box27686_9_gram60_left.bind (run row27686Orientation.signs 9 0x43714370974091749173a471547197417031)) = box27686_9_gram61_run0 := by decide +kernel

private theorem box27686_9_gram61_run : box27686_9_gram60_left.bind (run row27686Orientation.signs 9 0x43714370974091749173a471547197417031) = box27686_9_gram61_run0 :=
  box27686_9_gram61_run0_eq

private def box27686_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram61_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram61_left : Option (Grid 12) := box27686_9_gram61_leftRows.map Grid.ofRows
private theorem box27686_9_gram61_left_eq : splitChild? row27686Orientation.signs box27686_9_gram61_run0 0 0 1 10 (41842886894570) false = box27686_9_gram61_left := by decide +kernel

private def box27686_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram61_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram61_right : Option (Grid 12) := box27686_9_gram61_rightRows.map Grid.ofRows
private theorem box27686_9_gram61_right_eq : splitChild? row27686Orientation.signs box27686_9_gram61_run0 0 0 1 10 (41842886894570) true = box27686_9_gram61_right := by decide +kernel

private def box27686_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471))).map Grid.toRows)
private def box27686_9_gram62_run0 : Option (Grid 12) := box27686_9_gram62_run0Rows.map Grid.ofRows
private theorem box27686_9_gram62_run0_eq : (box27686_9_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471)) = box27686_9_gram62_run0 := by decide +kernel

private theorem box27686_9_gram62_run : box27686_9_gram61_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471) = box27686_9_gram62_run0 :=
  box27686_9_gram62_run0_eq

def box27686_9_gram62 : Tree 12 := .close 9 0x987387a19871874184a184a585a154a1a471
private theorem box27686_9_gram62_checked : box27686_9_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram62_run (by decide +kernel)

private def box27686_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_9_gram63_run0 : Option (Grid 12) := box27686_9_gram63_run0Rows.map Grid.ofRows
private theorem box27686_9_gram63_run0_eq : (box27686_9_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_9_gram63_run0 := by decide +kernel

private theorem box27686_9_gram63_run : box27686_9_gram61_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_9_gram63_run0 :=
  box27686_9_gram63_run0_eq

def box27686_9_gram63 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_9_gram63_checked : box27686_9_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram63_run (by decide +kernel)

def box27686_9_gram61 : Tree 12 := .split 9 0x43714370974091749173a471547197417031 1 10 (41842886894570) box27686_9_gram62 box27686_9_gram63
private theorem box27686_9_gram61_checked : box27686_9_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram61_run box27686_9_gram61_left_eq box27686_9_gram61_right_eq box27686_9_gram62_checked box27686_9_gram63_checked

private def box27686_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_9_gram64_run0 : Option (Grid 12) := box27686_9_gram64_run0Rows.map Grid.ofRows
private theorem box27686_9_gram64_run0_eq : (box27686_9_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_9_gram64_run0 := by decide +kernel

private theorem box27686_9_gram64_run : box27686_9_gram60_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_9_gram64_run0 :=
  box27686_9_gram64_run0_eq

private def box27686_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram64_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram64_left : Option (Grid 12) := box27686_9_gram64_leftRows.map Grid.ofRows
private theorem box27686_9_gram64_left_eq : splitChild? row27686Orientation.signs box27686_9_gram64_run0 0 0 1 10 (41842886894570) false = box27686_9_gram64_left := by decide +kernel

private def box27686_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram64_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram64_right : Option (Grid 12) := box27686_9_gram64_rightRows.map Grid.ofRows
private theorem box27686_9_gram64_right_eq : splitChild? row27686Orientation.signs box27686_9_gram64_run0 0 0 1 10 (41842886894570) true = box27686_9_gram64_right := by decide +kernel

private def box27686_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_9_gram65_run0 : Option (Grid 12) := box27686_9_gram65_run0Rows.map Grid.ofRows
private theorem box27686_9_gram65_run0_eq : (box27686_9_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_9_gram65_run0 := by decide +kernel

private theorem box27686_9_gram65_run : box27686_9_gram64_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_9_gram65_run0 :=
  box27686_9_gram65_run0_eq

private def box27686_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram65_run0 0 0 3 7 (1031904567684) false).map Grid.toRows)
private def box27686_9_gram65_left : Option (Grid 12) := box27686_9_gram65_leftRows.map Grid.ofRows
private theorem box27686_9_gram65_left_eq : splitChild? row27686Orientation.signs box27686_9_gram65_run0 0 0 3 7 (1031904567684) false = box27686_9_gram65_left := by decide +kernel

private def box27686_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram65_run0 0 0 3 7 (1031904567684) true).map Grid.toRows)
private def box27686_9_gram65_right : Option (Grid 12) := box27686_9_gram65_rightRows.map Grid.ofRows
private theorem box27686_9_gram65_right_eq : splitChild? row27686Orientation.signs box27686_9_gram65_run0 0 0 3 7 (1031904567684) true = box27686_9_gram65_right := by decide +kernel

private def box27686_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram65_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031))).map Grid.toRows)
private def box27686_9_gram66_run0 : Option (Grid 12) := box27686_9_gram66_run0Rows.map Grid.ofRows
private theorem box27686_9_gram66_run0_eq : (box27686_9_gram65_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031)) = box27686_9_gram66_run0 := by decide +kernel

private theorem box27686_9_gram66_run : box27686_9_gram65_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3419143a37143717031) = box27686_9_gram66_run0 :=
  box27686_9_gram66_run0_eq

def box27686_9_gram66 : Tree 12 := .close 10 0x987387a19871974087a3a3419143a37143717031
private theorem box27686_9_gram66_checked : box27686_9_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram66_run (by decide +kernel)

private def box27686_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram65_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031))).map Grid.toRows)
private def box27686_9_gram67_run0 : Option (Grid 12) := box27686_9_gram67_run0Rows.map Grid.ofRows
private theorem box27686_9_gram67_run0_eq : (box27686_9_gram65_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031)) = box27686_9_gram67_run0 := by decide +kernel

private theorem box27686_9_gram67_run : box27686_9_gram65_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031) = box27686_9_gram67_run0 :=
  box27686_9_gram67_run0_eq

def box27686_9_gram67 : Tree 12 := .close 9 0x987387a19871974087a3a341a37143717031
private theorem box27686_9_gram67_checked : box27686_9_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram67_run (by decide +kernel)

def box27686_9_gram65 : Tree 12 := .split 3 0x437575a154a1 3 7 (1031904567684) box27686_9_gram66 box27686_9_gram67
private theorem box27686_9_gram65_checked : box27686_9_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram65_run box27686_9_gram65_left_eq box27686_9_gram65_right_eq box27686_9_gram66_checked box27686_9_gram67_checked

private def box27686_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_9_gram68_run0 : Option (Grid 12) := box27686_9_gram68_run0Rows.map Grid.ofRows
private theorem box27686_9_gram68_run0_eq : (box27686_9_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471)) = box27686_9_gram68_run0 := by decide +kernel

private theorem box27686_9_gram68_run : box27686_9_gram64_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471) = box27686_9_gram68_run0 :=
  box27686_9_gram68_run0_eq

def box27686_9_gram68 : Tree 12 := .close 13 0x987387a19871974087a39741a34191434371437575a154a1a471
private theorem box27686_9_gram68_checked : box27686_9_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram68_run (by decide +kernel)

def box27686_9_gram64 : Tree 12 := .split 3 0x547197417031 1 10 (41842886894570) box27686_9_gram65 box27686_9_gram68
private theorem box27686_9_gram64_checked : box27686_9_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram64_run box27686_9_gram64_left_eq box27686_9_gram64_right_eq box27686_9_gram65_checked box27686_9_gram68_checked

def box27686_9_gram60 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram61 box27686_9_gram64
private theorem box27686_9_gram60_checked : box27686_9_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram60_run box27686_9_gram60_left_eq box27686_9_gram60_right_eq box27686_9_gram61_checked box27686_9_gram64_checked

def box27686_9_gram56 : Tree 12 := .split 0 0x0 3 7 (-11003575320874) box27686_9_gram57 box27686_9_gram60
private theorem box27686_9_gram56_checked : box27686_9_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram56_run box27686_9_gram56_left_eq box27686_9_gram56_right_eq box27686_9_gram57_checked box27686_9_gram60_checked

private def box27686_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram55_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_9_gram69_run0 : Option (Grid 12) := box27686_9_gram69_run0Rows.map Grid.ofRows
private theorem box27686_9_gram69_run0_eq : (box27686_9_gram55_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_9_gram69_run0 := by decide +kernel

private theorem box27686_9_gram69_run : box27686_9_gram55_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_9_gram69_run0 :=
  box27686_9_gram69_run0_eq

private def box27686_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram69_left : Option (Grid 12) := box27686_9_gram69_leftRows.map Grid.ofRows
private theorem box27686_9_gram69_left_eq : splitChild? row27686Orientation.signs box27686_9_gram69_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram69_left := by decide +kernel

private def box27686_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram69_right : Option (Grid 12) := box27686_9_gram69_rightRows.map Grid.ofRows
private theorem box27686_9_gram69_right_eq : splitChild? row27686Orientation.signs box27686_9_gram69_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram69_right := by decide +kernel

private theorem box27686_9_gram70_run : box27686_9_gram69_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram69_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram69_left

private def box27686_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_left 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram70_left : Option (Grid 12) := box27686_9_gram70_leftRows.map Grid.ofRows
private theorem box27686_9_gram70_left_eq : splitChild? row27686Orientation.signs box27686_9_gram69_left 0 0 1 7 (-135438415910918) false = box27686_9_gram70_left := by decide +kernel

private def box27686_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_left 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram70_right : Option (Grid 12) := box27686_9_gram70_rightRows.map Grid.ofRows
private theorem box27686_9_gram70_right_eq : splitChild? row27686Orientation.signs box27686_9_gram69_left 0 0 1 7 (-135438415910918) true = box27686_9_gram70_right := by decide +kernel

private def box27686_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram70_left.bind (run row27686Orientation.signs 19 0x73a8879373a8879373a887939831917397409073a341403197404371435154a1a47197417031))).map Grid.toRows)
private def box27686_9_gram71_run0 : Option (Grid 12) := box27686_9_gram71_run0Rows.map Grid.ofRows
private theorem box27686_9_gram71_run0_eq : (box27686_9_gram70_left.bind (run row27686Orientation.signs 19 0x73a8879373a8879373a887939831917397409073a341403197404371435154a1a47197417031)) = box27686_9_gram71_run0 := by decide +kernel

private theorem box27686_9_gram71_run : box27686_9_gram70_left.bind (run row27686Orientation.signs 19 0x73a8879373a8879373a887939831917397409073a341403197404371435154a1a47197417031) = box27686_9_gram71_run0 :=
  box27686_9_gram71_run0_eq

def box27686_9_gram71 : Tree 12 := .close 19 0x73a8879373a8879373a887939831917397409073a341403197404371435154a1a47197417031
private theorem box27686_9_gram71_checked : box27686_9_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram71_run (by decide +kernel)

private def box27686_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram70_right.bind (run row27686Orientation.signs 17 0x98318793917380919831974091404031917343719740437575a154a1a47197417031))).map Grid.toRows)
private def box27686_9_gram72_run0 : Option (Grid 12) := box27686_9_gram72_run0Rows.map Grid.ofRows
private theorem box27686_9_gram72_run0_eq : (box27686_9_gram70_right.bind (run row27686Orientation.signs 17 0x98318793917380919831974091404031917343719740437575a154a1a47197417031)) = box27686_9_gram72_run0 := by decide +kernel

private theorem box27686_9_gram72_run : box27686_9_gram70_right.bind (run row27686Orientation.signs 17 0x98318793917380919831974091404031917343719740437575a154a1a47197417031) = box27686_9_gram72_run0 :=
  box27686_9_gram72_run0_eq

private def box27686_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram72_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram72_left : Option (Grid 12) := box27686_9_gram72_leftRows.map Grid.ofRows
private theorem box27686_9_gram72_left_eq : splitChild? row27686Orientation.signs box27686_9_gram72_run0 0 0 1 10 (88640651402743) false = box27686_9_gram72_left := by decide +kernel

private def box27686_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram72_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram72_right : Option (Grid 12) := box27686_9_gram72_rightRows.map Grid.ofRows
private theorem box27686_9_gram72_right_eq : splitChild? row27686Orientation.signs box27686_9_gram72_run0 0 0 1 10 (88640651402743) true = box27686_9_gram72_right := by decide +kernel

private def box27686_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram72_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_9_gram73_run0 : Option (Grid 12) := box27686_9_gram73_run0Rows.map Grid.ofRows
private theorem box27686_9_gram73_run0_eq : (box27686_9_gram72_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_9_gram73_run0 := by decide +kernel

private theorem box27686_9_gram73_run : box27686_9_gram72_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_9_gram73_run0 :=
  box27686_9_gram73_run0_eq

def box27686_9_gram73 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_9_gram73_checked : box27686_9_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram73_run (by decide +kernel)

private def box27686_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram72_right.bind (run row27686Orientation.signs 21 0x987397a187a1813080a973a890a8a09487a380a3a983a083a341a041a490a940a983a083a471a341a041))).map Grid.toRows)
private def box27686_9_gram74_run0 : Option (Grid 12) := box27686_9_gram74_run0Rows.map Grid.ofRows
private theorem box27686_9_gram74_run0_eq : (box27686_9_gram72_right.bind (run row27686Orientation.signs 21 0x987397a187a1813080a973a890a8a09487a380a3a983a083a341a041a490a940a983a083a471a341a041)) = box27686_9_gram74_run0 := by decide +kernel

private theorem box27686_9_gram74_run : box27686_9_gram72_right.bind (run row27686Orientation.signs 21 0x987397a187a1813080a973a890a8a09487a380a3a983a083a341a041a490a940a983a083a471a341a041) = box27686_9_gram74_run0 :=
  box27686_9_gram74_run0_eq

def box27686_9_gram74 : Tree 12 := .close 21 0x987397a187a1813080a973a890a8a09487a380a3a983a083a341a041a490a940a983a083a471a341a041
private theorem box27686_9_gram74_checked : box27686_9_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram74_run (by decide +kernel)

def box27686_9_gram72 : Tree 12 := .split 17 0x98318793917380919831974091404031917343719740437575a154a1a47197417031 1 10 (88640651402743) box27686_9_gram73 box27686_9_gram74
private theorem box27686_9_gram72_checked : box27686_9_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram72_run box27686_9_gram72_left_eq box27686_9_gram72_right_eq box27686_9_gram73_checked box27686_9_gram74_checked

def box27686_9_gram70 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram71 box27686_9_gram72
private theorem box27686_9_gram70_checked : box27686_9_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram70_run box27686_9_gram70_left_eq box27686_9_gram70_right_eq box27686_9_gram71_checked box27686_9_gram72_checked

private theorem box27686_9_gram75_run : box27686_9_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram69_right

private def box27686_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_right 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram75_left : Option (Grid 12) := box27686_9_gram75_leftRows.map Grid.ofRows
private theorem box27686_9_gram75_left_eq : splitChild? row27686Orientation.signs box27686_9_gram69_right 0 0 1 7 (-135438415910918) false = box27686_9_gram75_left := by decide +kernel

private def box27686_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram69_right 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram75_right : Option (Grid 12) := box27686_9_gram75_rightRows.map Grid.ofRows
private theorem box27686_9_gram75_right_eq : splitChild? row27686Orientation.signs box27686_9_gram69_right 0 0 1 7 (-135438415910918) true = box27686_9_gram75_right := by decide +kernel

private def box27686_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram75_left.bind (run row27686Orientation.signs 8 0x91739073437143709740a47197417031))).map Grid.toRows)
private def box27686_9_gram76_run0 : Option (Grid 12) := box27686_9_gram76_run0Rows.map Grid.ofRows
private theorem box27686_9_gram76_run0_eq : (box27686_9_gram75_left.bind (run row27686Orientation.signs 8 0x91739073437143709740a47197417031)) = box27686_9_gram76_run0 := by decide +kernel

private theorem box27686_9_gram76_run : box27686_9_gram75_left.bind (run row27686Orientation.signs 8 0x91739073437143709740a47197417031) = box27686_9_gram76_run0 :=
  box27686_9_gram76_run0_eq

private def box27686_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram76_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram76_left : Option (Grid 12) := box27686_9_gram76_leftRows.map Grid.ofRows
private theorem box27686_9_gram76_left_eq : splitChild? row27686Orientation.signs box27686_9_gram76_run0 0 0 1 10 (88640651402743) false = box27686_9_gram76_left := by decide +kernel

private def box27686_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram76_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram76_right : Option (Grid 12) := box27686_9_gram76_rightRows.map Grid.ofRows
private theorem box27686_9_gram76_right_eq : splitChild? row27686Orientation.signs box27686_9_gram76_run0 0 0 1 10 (88640651402743) true = box27686_9_gram76_right := by decide +kernel

private def box27686_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_9_gram77_run0 : Option (Grid 12) := box27686_9_gram77_run0Rows.map Grid.ofRows
private theorem box27686_9_gram77_run0_eq : (box27686_9_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_9_gram77_run0 := by decide +kernel

private theorem box27686_9_gram77_run : box27686_9_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_9_gram77_run0 :=
  box27686_9_gram77_run0_eq

def box27686_9_gram77 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_9_gram77_checked : box27686_9_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram77_run (by decide +kernel)

private def box27686_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram76_right.bind (run row27686Orientation.signs 13 0xa094a983987087a38073a051a341a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_9_gram78_run0 : Option (Grid 12) := box27686_9_gram78_run0Rows.map Grid.ofRows
private theorem box27686_9_gram78_run0_eq : (box27686_9_gram76_right.bind (run row27686Orientation.signs 13 0xa094a983987087a38073a051a341a041504187a354a1a471a341)) = box27686_9_gram78_run0 := by decide +kernel

private theorem box27686_9_gram78_run : box27686_9_gram76_right.bind (run row27686Orientation.signs 13 0xa094a983987087a38073a051a341a041504187a354a1a471a341) = box27686_9_gram78_run0 :=
  box27686_9_gram78_run0_eq

def box27686_9_gram78 : Tree 12 := .close 13 0xa094a983987087a38073a051a341a041504187a354a1a471a341
private theorem box27686_9_gram78_checked : box27686_9_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram78_run (by decide +kernel)

def box27686_9_gram76 : Tree 12 := .split 8 0x91739073437143709740a47197417031 1 10 (88640651402743) box27686_9_gram77 box27686_9_gram78
private theorem box27686_9_gram76_checked : box27686_9_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram76_run box27686_9_gram76_left_eq box27686_9_gram76_right_eq box27686_9_gram77_checked box27686_9_gram78_checked

private def box27686_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram75_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_9_gram79_run0 : Option (Grid 12) := box27686_9_gram79_run0Rows.map Grid.ofRows
private theorem box27686_9_gram79_run0_eq : (box27686_9_gram75_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_9_gram79_run0 := by decide +kernel

private theorem box27686_9_gram79_run : box27686_9_gram75_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_9_gram79_run0 :=
  box27686_9_gram79_run0_eq

private def box27686_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram79_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram79_left : Option (Grid 12) := box27686_9_gram79_leftRows.map Grid.ofRows
private theorem box27686_9_gram79_left_eq : splitChild? row27686Orientation.signs box27686_9_gram79_run0 0 0 1 10 (88640651402743) false = box27686_9_gram79_left := by decide +kernel

private def box27686_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram79_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram79_right : Option (Grid 12) := box27686_9_gram79_rightRows.map Grid.ofRows
private theorem box27686_9_gram79_right_eq : splitChild? row27686Orientation.signs box27686_9_gram79_run0 0 0 1 10 (88640651402743) true = box27686_9_gram79_right := by decide +kernel

private def box27686_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram79_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_9_gram80_run0 : Option (Grid 12) := box27686_9_gram80_run0Rows.map Grid.ofRows
private theorem box27686_9_gram80_run0_eq : (box27686_9_gram79_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_9_gram80_run0 := by decide +kernel

private theorem box27686_9_gram80_run : box27686_9_gram79_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_9_gram80_run0 :=
  box27686_9_gram80_run0_eq

def box27686_9_gram80 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_9_gram80_checked : box27686_9_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram80_run (by decide +kernel)

private def box27686_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram79_right.bind (run row27686Orientation.signs 24 0x90a880a7a0948793a983807387a19871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_9_gram81_run0 : Option (Grid 12) := box27686_9_gram81_run0Rows.map Grid.ofRows
private theorem box27686_9_gram81_run0_eq : (box27686_9_gram79_right.bind (run row27686Orientation.signs 24 0x90a880a7a0948793a983807387a19871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471)) = box27686_9_gram81_run0 := by decide +kernel

private theorem box27686_9_gram81_run : box27686_9_gram79_right.bind (run row27686Orientation.signs 24 0x90a880a7a0948793a983807387a19871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471) = box27686_9_gram81_run0 :=
  box27686_9_gram81_run0_eq

def box27686_9_gram81 : Tree 12 := .close 24 0x90a880a7a0948793a983807387a19871a341a49087a3a983a341a490a9839871a94087a3a051a341a041504154a1a471
private theorem box27686_9_gram81_checked : box27686_9_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram81_run (by decide +kernel)

def box27686_9_gram79 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (88640651402743) box27686_9_gram80 box27686_9_gram81
private theorem box27686_9_gram79_checked : box27686_9_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram79_run box27686_9_gram79_left_eq box27686_9_gram79_right_eq box27686_9_gram80_checked box27686_9_gram81_checked

def box27686_9_gram75 : Tree 12 := .split 0 0x0 1 7 (-135438415910918) box27686_9_gram76 box27686_9_gram79
private theorem box27686_9_gram75_checked : box27686_9_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram75_run box27686_9_gram75_left_eq box27686_9_gram75_right_eq box27686_9_gram76_checked box27686_9_gram79_checked

def box27686_9_gram69 : Tree 12 := .split 2 0xa941a471 3 7 (-11003575320874) box27686_9_gram70 box27686_9_gram75
private theorem box27686_9_gram69_checked : box27686_9_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram69_run box27686_9_gram69_left_eq box27686_9_gram69_right_eq box27686_9_gram70_checked box27686_9_gram75_checked

def box27686_9_gram55 : Tree 12 := .split 0 0x0 1 10 (65241769148657) box27686_9_gram56 box27686_9_gram69
private theorem box27686_9_gram55_checked : box27686_9_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram55_run box27686_9_gram55_left_eq box27686_9_gram55_right_eq box27686_9_gram56_checked box27686_9_gram69_checked

def box27686_9_gram43 : Tree 12 := .split 0 0x0 1 7 (-158837298165004) box27686_9_gram44 box27686_9_gram55
private theorem box27686_9_gram43_checked : box27686_9_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram43_run box27686_9_gram43_left_eq box27686_9_gram43_right_eq box27686_9_gram44_checked box27686_9_gram55_checked

def box27686_9_gram23 : Tree 12 := .split 0 0x0 3 7 (-35074535097991) box27686_9_gram24 box27686_9_gram43
theorem box27686_9_gram23_checked : box27686_9_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram23_run box27686_9_gram23_left_eq box27686_9_gram23_right_eq box27686_9_gram24_checked box27686_9_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
