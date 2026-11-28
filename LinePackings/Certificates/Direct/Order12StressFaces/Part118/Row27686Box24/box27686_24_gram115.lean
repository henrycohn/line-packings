module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram114_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_24_gram115_run0 : Option (Grid 12) := box27686_24_gram115_run0Rows.map Grid.ofRows
private theorem box27686_24_gram115_run0_eq : (box27686_24_gram114_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_24_gram115_run0 := by decide +kernel

private theorem box27686_24_gram115_run : box27686_24_gram114_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_24_gram115_run0 :=
  box27686_24_gram115_run0_eq

private def box27686_24_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram115_run0 0 0 1 10 (162951414352494) false).map Grid.toRows)
private def box27686_24_gram115_left : Option (Grid 12) := box27686_24_gram115_leftRows.map Grid.ofRows
private theorem box27686_24_gram115_left_eq : splitChild? row27686Orientation.signs box27686_24_gram115_run0 0 0 1 10 (162951414352494) false = box27686_24_gram115_left := by decide +kernel

private def box27686_24_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram115_run0 0 0 1 10 (162951414352494) true).map Grid.toRows)
private def box27686_24_gram115_right : Option (Grid 12) := box27686_24_gram115_rightRows.map Grid.ofRows
private theorem box27686_24_gram115_right_eq : splitChild? row27686Orientation.signs box27686_24_gram115_run0 0 0 1 10 (162951414352494) true = box27686_24_gram115_right := by decide +kernel

private theorem box27686_24_gram116_run : box27686_24_gram115_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram115_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram115_left

private def box27686_24_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram115_left 0 0 1 7 (-162951414352495) false).map Grid.toRows)
private def box27686_24_gram116_left : Option (Grid 12) := box27686_24_gram116_leftRows.map Grid.ofRows
private theorem box27686_24_gram116_left_eq : splitChild? row27686Orientation.signs box27686_24_gram115_left 0 0 1 7 (-162951414352495) false = box27686_24_gram116_left := by decide +kernel

private def box27686_24_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram115_left 0 0 1 7 (-162951414352495) true).map Grid.toRows)
private def box27686_24_gram116_right : Option (Grid 12) := box27686_24_gram116_rightRows.map Grid.ofRows
private theorem box27686_24_gram116_right_eq : splitChild? row27686Orientation.signs box27686_24_gram115_left 0 0 1 7 (-162951414352495) true = box27686_24_gram116_right := by decide +kernel

private def box27686_24_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram116_left.bind (run row27686Orientation.signs 8 0x4351a04154a1a4717031974071307031))).map Grid.toRows)
private def box27686_24_gram117_run0 : Option (Grid 12) := box27686_24_gram117_run0Rows.map Grid.ofRows
private theorem box27686_24_gram117_run0_eq : (box27686_24_gram116_left.bind (run row27686Orientation.signs 8 0x4351a04154a1a4717031974071307031)) = box27686_24_gram117_run0 := by decide +kernel

private theorem box27686_24_gram117_run : box27686_24_gram116_left.bind (run row27686Orientation.signs 8 0x4351a04154a1a4717031974071307031) = box27686_24_gram117_run0 :=
  box27686_24_gram117_run0_eq

private def box27686_24_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram117_run0 0 0 3 7 (-51665818543026) false).map Grid.toRows)
private def box27686_24_gram117_left : Option (Grid 12) := box27686_24_gram117_leftRows.map Grid.ofRows
private theorem box27686_24_gram117_left_eq : splitChild? row27686Orientation.signs box27686_24_gram117_run0 0 0 3 7 (-51665818543026) false = box27686_24_gram117_left := by decide +kernel

private def box27686_24_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram117_run0 0 0 3 7 (-51665818543026) true).map Grid.toRows)
private def box27686_24_gram117_right : Option (Grid 12) := box27686_24_gram117_rightRows.map Grid.ofRows
private theorem box27686_24_gram117_right_eq : splitChild? row27686Orientation.signs box27686_24_gram117_run0 0 0 3 7 (-51665818543026) true = box27686_24_gram117_right := by decide +kernel

private def box27686_24_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram117_left.bind (run row27686Orientation.signs 27 0x41734371713073a887937341703198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130))).map Grid.toRows)
private def box27686_24_gram118_run0 : Option (Grid 12) := box27686_24_gram118_run0Rows.map Grid.ofRows
private theorem box27686_24_gram118_run0_eq : (box27686_24_gram117_left.bind (run row27686Orientation.signs 27 0x41734371713073a887937341703198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130)) = box27686_24_gram118_run0 := by decide +kernel

private theorem box27686_24_gram118_run : box27686_24_gram117_left.bind (run row27686Orientation.signs 27 0x41734371713073a887937341703198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130) = box27686_24_gram118_run0 :=
  box27686_24_gram118_run0_eq

def box27686_24_gram118 : Tree 12 := .close 27 0x41734371713073a887937341703198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130
private theorem box27686_24_gram118_checked : box27686_24_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram118_run (by decide +kernel)

private def box27686_24_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram117_right.bind (run row27686Orientation.signs 6 0x974040319073437170317130))).map Grid.toRows)
private def box27686_24_gram119_run0 : Option (Grid 12) := box27686_24_gram119_run0Rows.map Grid.ofRows
private theorem box27686_24_gram119_run0_eq : (box27686_24_gram117_right.bind (run row27686Orientation.signs 6 0x974040319073437170317130)) = box27686_24_gram119_run0 := by decide +kernel

private theorem box27686_24_gram119_run : box27686_24_gram117_right.bind (run row27686Orientation.signs 6 0x974040319073437170317130) = box27686_24_gram119_run0 :=
  box27686_24_gram119_run0_eq

private def box27686_24_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram119_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram119_left : Option (Grid 12) := box27686_24_gram119_leftRows.map Grid.ofRows
private theorem box27686_24_gram119_left_eq : splitChild? row27686Orientation.signs box27686_24_gram119_run0 0 0 1 10 (140224205541154) false = box27686_24_gram119_left := by decide +kernel

private def box27686_24_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram119_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram119_right : Option (Grid 12) := box27686_24_gram119_rightRows.map Grid.ofRows
private theorem box27686_24_gram119_right_eq : splitChild? row27686Orientation.signs box27686_24_gram119_run0 0 0 1 10 (140224205541154) true = box27686_24_gram119_right := by decide +kernel

private def box27686_24_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram119_left.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_24_gram120_run0 : Option (Grid 12) := box27686_24_gram120_run0Rows.map Grid.ofRows
private theorem box27686_24_gram120_run0_eq : (box27686_24_gram119_left.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_24_gram120_run0 := by decide +kernel

private theorem box27686_24_gram120_run : box27686_24_gram119_left.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_24_gram120_run0 :=
  box27686_24_gram120_run0_eq

private def box27686_24_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram120_run0 0 0 3 7 (-39844379883108) false).map Grid.toRows)
private def box27686_24_gram120_left : Option (Grid 12) := box27686_24_gram120_leftRows.map Grid.ofRows
private theorem box27686_24_gram120_left_eq : splitChild? row27686Orientation.signs box27686_24_gram120_run0 0 0 3 7 (-39844379883108) false = box27686_24_gram120_left := by decide +kernel

private def box27686_24_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram120_run0 0 0 3 7 (-39844379883108) true).map Grid.toRows)
private def box27686_24_gram120_right : Option (Grid 12) := box27686_24_gram120_rightRows.map Grid.ofRows
private theorem box27686_24_gram120_right_eq : splitChild? row27686Orientation.signs box27686_24_gram120_run0 0 0 3 7 (-39844379883108) true = box27686_24_gram120_right := by decide +kernel

private def box27686_24_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram120_left.bind (run row27686Orientation.signs 9 0x73a88793a341987087a38073a47143717130))).map Grid.toRows)
private def box27686_24_gram121_run0 : Option (Grid 12) := box27686_24_gram121_run0Rows.map Grid.ofRows
private theorem box27686_24_gram121_run0_eq : (box27686_24_gram120_left.bind (run row27686Orientation.signs 9 0x73a88793a341987087a38073a47143717130)) = box27686_24_gram121_run0 := by decide +kernel

private theorem box27686_24_gram121_run : box27686_24_gram120_left.bind (run row27686Orientation.signs 9 0x73a88793a341987087a38073a47143717130) = box27686_24_gram121_run0 :=
  box27686_24_gram121_run0_eq

def box27686_24_gram121 : Tree 12 := .close 9 0x73a88793a341987087a38073a47143717130
private theorem box27686_24_gram121_checked : box27686_24_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram121_run (by decide +kernel)

private def box27686_24_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram120_right.bind (run row27686Orientation.signs 8 0x73a88793a37198709740713087a37031))).map Grid.toRows)
private def box27686_24_gram122_run0 : Option (Grid 12) := box27686_24_gram122_run0Rows.map Grid.ofRows
private theorem box27686_24_gram122_run0_eq : (box27686_24_gram120_right.bind (run row27686Orientation.signs 8 0x73a88793a37198709740713087a37031)) = box27686_24_gram122_run0 := by decide +kernel

private theorem box27686_24_gram122_run : box27686_24_gram120_right.bind (run row27686Orientation.signs 8 0x73a88793a37198709740713087a37031) = box27686_24_gram122_run0 :=
  box27686_24_gram122_run0_eq

def box27686_24_gram122 : Tree 12 := .close 8 0x73a88793a37198709740713087a37031
private theorem box27686_24_gram122_checked : box27686_24_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram122_run (by decide +kernel)

def box27686_24_gram120 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-39844379883108) box27686_24_gram121 box27686_24_gram122
private theorem box27686_24_gram120_checked : box27686_24_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram120_run box27686_24_gram120_left_eq box27686_24_gram120_right_eq box27686_24_gram121_checked box27686_24_gram122_checked

private def box27686_24_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram119_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041))).map Grid.toRows)
private def box27686_24_gram123_run0 : Option (Grid 12) := box27686_24_gram123_run0Rows.map Grid.ofRows
private theorem box27686_24_gram123_run0_eq : (box27686_24_gram119_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041)) = box27686_24_gram123_run0 := by decide +kernel

private theorem box27686_24_gram123_run : box27686_24_gram119_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041) = box27686_24_gram123_run0 :=
  box27686_24_gram123_run0_eq

private def box27686_24_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram123_run0 0 0 3 7 (-39844379883108) false).map Grid.toRows)
private def box27686_24_gram123_left : Option (Grid 12) := box27686_24_gram123_leftRows.map Grid.ofRows
private theorem box27686_24_gram123_left_eq : splitChild? row27686Orientation.signs box27686_24_gram123_run0 0 0 3 7 (-39844379883108) false = box27686_24_gram123_left := by decide +kernel

private def box27686_24_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram123_run0 0 0 3 7 (-39844379883108) true).map Grid.toRows)
private def box27686_24_gram123_right : Option (Grid 12) := box27686_24_gram123_rightRows.map Grid.ofRows
private theorem box27686_24_gram123_right_eq : splitChild? row27686Orientation.signs box27686_24_gram123_run0 0 0 3 7 (-39844379883108) true = box27686_24_gram123_right := by decide +kernel

private def box27686_24_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram123_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130))).map Grid.toRows)
private def box27686_24_gram124_run0 : Option (Grid 12) := box27686_24_gram124_run0Rows.map Grid.ofRows
private theorem box27686_24_gram124_run0_eq : (box27686_24_gram123_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130)) = box27686_24_gram124_run0 := by decide +kernel

private theorem box27686_24_gram124_run : box27686_24_gram123_left.bind (run row27686Orientation.signs 7 0x73a88793974073a8879370317130) = box27686_24_gram124_run0 :=
  box27686_24_gram124_run0_eq

def box27686_24_gram124 : Tree 12 := .close 7 0x73a88793974073a8879370317130
private theorem box27686_24_gram124_checked : box27686_24_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram124_run (by decide +kernel)

private def box27686_24_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram123_right.bind (run row27686Orientation.signs 12 0x73a88793974073a887937031403197407130437170317130))).map Grid.toRows)
private def box27686_24_gram125_run0 : Option (Grid 12) := box27686_24_gram125_run0Rows.map Grid.ofRows
private theorem box27686_24_gram125_run0_eq : (box27686_24_gram123_right.bind (run row27686Orientation.signs 12 0x73a88793974073a887937031403197407130437170317130)) = box27686_24_gram125_run0 := by decide +kernel

private theorem box27686_24_gram125_run : box27686_24_gram123_right.bind (run row27686Orientation.signs 12 0x73a88793974073a887937031403197407130437170317130) = box27686_24_gram125_run0 :=
  box27686_24_gram125_run0_eq

def box27686_24_gram125 : Tree 12 := .close 12 0x73a88793974073a887937031403197407130437170317130
private theorem box27686_24_gram125_checked : box27686_24_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram125_run (by decide +kernel)

def box27686_24_gram123 : Tree 12 := .split 5 0x987087a380a3a341a041 3 7 (-39844379883108) box27686_24_gram124 box27686_24_gram125
private theorem box27686_24_gram123_checked : box27686_24_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram123_run box27686_24_gram123_left_eq box27686_24_gram123_right_eq box27686_24_gram124_checked box27686_24_gram125_checked

def box27686_24_gram119 : Tree 12 := .split 6 0x974040319073437170317130 1 10 (140224205541154) box27686_24_gram120 box27686_24_gram123
private theorem box27686_24_gram119_checked : box27686_24_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram119_run box27686_24_gram119_left_eq box27686_24_gram119_right_eq box27686_24_gram120_checked box27686_24_gram123_checked

def box27686_24_gram117 : Tree 12 := .split 8 0x4351a04154a1a4717031974071307031 3 7 (-51665818543026) box27686_24_gram118 box27686_24_gram119
private theorem box27686_24_gram117_checked : box27686_24_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram116_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram117_run box27686_24_gram117_left_eq box27686_24_gram117_right_eq box27686_24_gram118_checked box27686_24_gram119_checked

private def box27686_24_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram116_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram126_run0 : Option (Grid 12) := box27686_24_gram126_run0Rows.map Grid.ofRows
private theorem box27686_24_gram126_run0_eq : (box27686_24_gram116_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_24_gram126_run0 := by decide +kernel

private theorem box27686_24_gram126_run : box27686_24_gram116_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_24_gram126_run0 :=
  box27686_24_gram126_run0_eq

private def box27686_24_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram126_run0 0 0 1 7 (-140224205541156) false).map Grid.toRows)
private def box27686_24_gram126_left : Option (Grid 12) := box27686_24_gram126_leftRows.map Grid.ofRows
private theorem box27686_24_gram126_left_eq : splitChild? row27686Orientation.signs box27686_24_gram126_run0 0 0 1 7 (-140224205541156) false = box27686_24_gram126_left := by decide +kernel

private def box27686_24_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram126_run0 0 0 1 7 (-140224205541156) true).map Grid.toRows)
private def box27686_24_gram126_right : Option (Grid 12) := box27686_24_gram126_rightRows.map Grid.ofRows
private theorem box27686_24_gram126_right_eq : splitChild? row27686Orientation.signs box27686_24_gram126_run0 0 0 1 7 (-140224205541156) true = box27686_24_gram126_right := by decide +kernel

private def box27686_24_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram126_left.bind (run row27686Orientation.signs 7 0x9740a94173417031403143719741))).map Grid.toRows)
private def box27686_24_gram127_run0 : Option (Grid 12) := box27686_24_gram127_run0Rows.map Grid.ofRows
private theorem box27686_24_gram127_run0_eq : (box27686_24_gram126_left.bind (run row27686Orientation.signs 7 0x9740a94173417031403143719741)) = box27686_24_gram127_run0 := by decide +kernel

private theorem box27686_24_gram127_run : box27686_24_gram126_left.bind (run row27686Orientation.signs 7 0x9740a94173417031403143719741) = box27686_24_gram127_run0 :=
  box27686_24_gram127_run0_eq

private def box27686_24_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram127_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram127_left : Option (Grid 12) := box27686_24_gram127_leftRows.map Grid.ofRows
private theorem box27686_24_gram127_left_eq : splitChild? row27686Orientation.signs box27686_24_gram127_run0 0 0 1 10 (140224205541154) false = box27686_24_gram127_left := by decide +kernel

private def box27686_24_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram127_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram127_right : Option (Grid 12) := box27686_24_gram127_rightRows.map Grid.ofRows
private theorem box27686_24_gram127_right_eq : splitChild? row27686Orientation.signs box27686_24_gram127_run0 0 0 1 10 (140224205541154) true = box27686_24_gram127_right := by decide +kernel

private def box27686_24_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram127_left.bind (run row27686Orientation.signs 4 0x80a3a041a471a341))).map Grid.toRows)
private def box27686_24_gram128_run0 : Option (Grid 12) := box27686_24_gram128_run0Rows.map Grid.ofRows
private theorem box27686_24_gram128_run0_eq : (box27686_24_gram127_left.bind (run row27686Orientation.signs 4 0x80a3a041a471a341)) = box27686_24_gram128_run0 := by decide +kernel

private theorem box27686_24_gram128_run : box27686_24_gram127_left.bind (run row27686Orientation.signs 4 0x80a3a041a471a341) = box27686_24_gram128_run0 :=
  box27686_24_gram128_run0_eq

private def box27686_24_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram128_run0 0 0 3 7 (-39662924370312) false).map Grid.toRows)
private def box27686_24_gram128_left : Option (Grid 12) := box27686_24_gram128_leftRows.map Grid.ofRows
private theorem box27686_24_gram128_left_eq : splitChild? row27686Orientation.signs box27686_24_gram128_run0 0 0 3 7 (-39662924370312) false = box27686_24_gram128_left := by decide +kernel

private def box27686_24_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram128_run0 0 0 3 7 (-39662924370312) true).map Grid.toRows)
private def box27686_24_gram128_right : Option (Grid 12) := box27686_24_gram128_rightRows.map Grid.ofRows
private theorem box27686_24_gram128_right_eq : splitChild? row27686Orientation.signs box27686_24_gram128_run0 0 0 3 7 (-39662924370312) true = box27686_24_gram128_right := by decide +kernel

private def box27686_24_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram128_left.bind (run row27686Orientation.signs 11 0x9870809198709740914087a380a391739073a3717031))).map Grid.toRows)
private def box27686_24_gram129_run0 : Option (Grid 12) := box27686_24_gram129_run0Rows.map Grid.ofRows
private theorem box27686_24_gram129_run0_eq : (box27686_24_gram128_left.bind (run row27686Orientation.signs 11 0x9870809198709740914087a380a391739073a3717031)) = box27686_24_gram129_run0 := by decide +kernel

private theorem box27686_24_gram129_run : box27686_24_gram128_left.bind (run row27686Orientation.signs 11 0x9870809198709740914087a380a391739073a3717031) = box27686_24_gram129_run0 :=
  box27686_24_gram129_run0_eq

private def box27686_24_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram129_run0 0 0 1 7 (-151587809946826) false).map Grid.toRows)
private def box27686_24_gram129_left : Option (Grid 12) := box27686_24_gram129_leftRows.map Grid.ofRows
private theorem box27686_24_gram129_left_eq : splitChild? row27686Orientation.signs box27686_24_gram129_run0 0 0 1 7 (-151587809946826) false = box27686_24_gram129_left := by decide +kernel

private def box27686_24_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram129_run0 0 0 1 7 (-151587809946826) true).map Grid.toRows)
private def box27686_24_gram129_right : Option (Grid 12) := box27686_24_gram129_rightRows.map Grid.ofRows
private theorem box27686_24_gram129_right_eq : splitChild? row27686Orientation.signs box27686_24_gram129_run0 0 0 1 7 (-151587809946826) true = box27686_24_gram129_right := by decide +kernel

private def box27686_24_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram129_left.bind (run row27686Orientation.signs 13 0xa09790a4a09497a3a983a0839743a971a471a371437173417031))).map Grid.toRows)
private def box27686_24_gram130_run0 : Option (Grid 12) := box27686_24_gram130_run0Rows.map Grid.ofRows
private theorem box27686_24_gram130_run0_eq : (box27686_24_gram129_left.bind (run row27686Orientation.signs 13 0xa09790a4a09497a3a983a0839743a971a471a371437173417031)) = box27686_24_gram130_run0 := by decide +kernel

private theorem box27686_24_gram130_run : box27686_24_gram129_left.bind (run row27686Orientation.signs 13 0xa09790a4a09497a3a983a0839743a971a471a371437173417031) = box27686_24_gram130_run0 :=
  box27686_24_gram130_run0_eq

def box27686_24_gram130 : Tree 12 := .close 13 0xa09790a4a09497a3a983a0839743a971a471a371437173417031
private theorem box27686_24_gram130_checked : box27686_24_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram129_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram130_run (by decide +kernel)

private def box27686_24_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram129_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_24_gram131_run0 : Option (Grid 12) := box27686_24_gram131_run0Rows.map Grid.ofRows
private theorem box27686_24_gram131_run0_eq : (box27686_24_gram129_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_24_gram131_run0 := by decide +kernel

private theorem box27686_24_gram131_run : box27686_24_gram129_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_24_gram131_run0 :=
  box27686_24_gram131_run0_eq

def box27686_24_gram131 : Tree 12 := .close 3 0x417343717341
private theorem box27686_24_gram131_checked : box27686_24_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram131_run (by decide +kernel)

def box27686_24_gram129 : Tree 12 := .split 11 0x9870809198709740914087a380a391739073a3717031 1 7 (-151587809946826) box27686_24_gram130 box27686_24_gram131
private theorem box27686_24_gram129_checked : box27686_24_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram129_run box27686_24_gram129_left_eq box27686_24_gram129_right_eq box27686_24_gram130_checked box27686_24_gram131_checked

private def box27686_24_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram128_right.bind (run row27686Orientation.signs 10 0x80919870917380919740914087a3917390737031))).map Grid.toRows)
private def box27686_24_gram132_run0 : Option (Grid 12) := box27686_24_gram132_run0Rows.map Grid.ofRows
private theorem box27686_24_gram132_run0_eq : (box27686_24_gram128_right.bind (run row27686Orientation.signs 10 0x80919870917380919740914087a3917390737031)) = box27686_24_gram132_run0 := by decide +kernel

private theorem box27686_24_gram132_run : box27686_24_gram128_right.bind (run row27686Orientation.signs 10 0x80919870917380919740914087a3917390737031) = box27686_24_gram132_run0 :=
  box27686_24_gram132_run0_eq

private def box27686_24_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram132_run0 0 0 1 7 (-151587809946826) false).map Grid.toRows)
private def box27686_24_gram132_left : Option (Grid 12) := box27686_24_gram132_leftRows.map Grid.ofRows
private theorem box27686_24_gram132_left_eq : splitChild? row27686Orientation.signs box27686_24_gram132_run0 0 0 1 7 (-151587809946826) false = box27686_24_gram132_left := by decide +kernel

private def box27686_24_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram132_run0 0 0 1 7 (-151587809946826) true).map Grid.toRows)
private def box27686_24_gram132_right : Option (Grid 12) := box27686_24_gram132_rightRows.map Grid.ofRows
private theorem box27686_24_gram132_right_eq : splitChild? row27686Orientation.signs box27686_24_gram132_run0 0 0 1 7 (-151587809946826) true = box27686_24_gram132_right := by decide +kernel

private def box27686_24_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram132_left.bind (run row27686Orientation.signs 18 0xa097a094a9839073a34197a0a4909870a940974087a3a983a0839073a471a37143717031))).map Grid.toRows)
private def box27686_24_gram133_run0 : Option (Grid 12) := box27686_24_gram133_run0Rows.map Grid.ofRows
private theorem box27686_24_gram133_run0_eq : (box27686_24_gram132_left.bind (run row27686Orientation.signs 18 0xa097a094a9839073a34197a0a4909870a940974087a3a983a0839073a471a37143717031)) = box27686_24_gram133_run0 := by decide +kernel

private theorem box27686_24_gram133_run : box27686_24_gram132_left.bind (run row27686Orientation.signs 18 0xa097a094a9839073a34197a0a4909870a940974087a3a983a0839073a471a37143717031) = box27686_24_gram133_run0 :=
  box27686_24_gram133_run0_eq

def box27686_24_gram133 : Tree 12 := .close 18 0xa097a094a9839073a34197a0a4909870a940974087a3a983a0839073a471a37143717031
private theorem box27686_24_gram133_checked : box27686_24_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram133_run (by decide +kernel)

private def box27686_24_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram132_right.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371))).map Grid.toRows)
private def box27686_24_gram134_run0 : Option (Grid 12) := box27686_24_gram134_run0Rows.map Grid.ofRows
private theorem box27686_24_gram134_run0_eq : (box27686_24_gram132_right.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371)) = box27686_24_gram134_run0 := by decide +kernel

private theorem box27686_24_gram134_run : box27686_24_gram132_right.bind (run row27686Orientation.signs 5 0x73a88793987087a3a371) = box27686_24_gram134_run0 :=
  box27686_24_gram134_run0_eq

def box27686_24_gram134 : Tree 12 := .close 5 0x73a88793987087a3a371
private theorem box27686_24_gram134_checked : box27686_24_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram134_run (by decide +kernel)

def box27686_24_gram132 : Tree 12 := .split 10 0x80919870917380919740914087a3917390737031 1 7 (-151587809946826) box27686_24_gram133 box27686_24_gram134
private theorem box27686_24_gram132_checked : box27686_24_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram132_run box27686_24_gram132_left_eq box27686_24_gram132_right_eq box27686_24_gram133_checked box27686_24_gram134_checked

def box27686_24_gram128 : Tree 12 := .split 4 0x80a3a041a471a341 3 7 (-39662924370312) box27686_24_gram129 box27686_24_gram132
private theorem box27686_24_gram128_checked : box27686_24_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram128_run box27686_24_gram128_left_eq box27686_24_gram128_right_eq box27686_24_gram129_checked box27686_24_gram132_checked

private def box27686_24_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram127_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_24_gram135_run0 : Option (Grid 12) := box27686_24_gram135_run0Rows.map Grid.ofRows
private theorem box27686_24_gram135_run0_eq : (box27686_24_gram127_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_24_gram135_run0 := by decide +kernel

private theorem box27686_24_gram135_run : box27686_24_gram127_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_24_gram135_run0 :=
  box27686_24_gram135_run0_eq

private def box27686_24_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram135_run0 0 0 3 7 (-39662924370312) false).map Grid.toRows)
private def box27686_24_gram135_left : Option (Grid 12) := box27686_24_gram135_leftRows.map Grid.ofRows
private theorem box27686_24_gram135_left_eq : splitChild? row27686Orientation.signs box27686_24_gram135_run0 0 0 3 7 (-39662924370312) false = box27686_24_gram135_left := by decide +kernel

private def box27686_24_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram135_run0 0 0 3 7 (-39662924370312) true).map Grid.toRows)
private def box27686_24_gram135_right : Option (Grid 12) := box27686_24_gram135_rightRows.map Grid.ofRows
private theorem box27686_24_gram135_right_eq : splitChild? row27686Orientation.signs box27686_24_gram135_run0 0 0 3 7 (-39662924370312) true = box27686_24_gram135_right := by decide +kernel

private def box27686_24_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram135_left.bind (run row27686Orientation.signs 12 0x9073809197409173a0414031974098109173907343717031))).map Grid.toRows)
private def box27686_24_gram136_run0 : Option (Grid 12) := box27686_24_gram136_run0Rows.map Grid.ofRows
private theorem box27686_24_gram136_run0_eq : (box27686_24_gram135_left.bind (run row27686Orientation.signs 12 0x9073809197409173a0414031974098109173907343717031)) = box27686_24_gram136_run0 := by decide +kernel

private theorem box27686_24_gram136_run : box27686_24_gram135_left.bind (run row27686Orientation.signs 12 0x9073809197409173a0414031974098109173907343717031) = box27686_24_gram136_run0 :=
  box27686_24_gram136_run0_eq

private def box27686_24_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram136_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram136_left : Option (Grid 12) := box27686_24_gram136_leftRows.map Grid.ofRows
private theorem box27686_24_gram136_left_eq : splitChild? row27686Orientation.signs box27686_24_gram136_run0 0 0 1 10 (151587809946824) false = box27686_24_gram136_left := by decide +kernel

private def box27686_24_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram136_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram136_right : Option (Grid 12) := box27686_24_gram136_rightRows.map Grid.ofRows
private theorem box27686_24_gram136_right_eq : splitChild? row27686Orientation.signs box27686_24_gram136_run0 0 0 1 10 (151587809946824) true = box27686_24_gram136_right := by decide +kernel

private def box27686_24_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram136_left.bind (run row27686Orientation.signs 16 0x71a9a9b8ba81a940b198b1939873b39887a39873a341987087a380a3a471a341))).map Grid.toRows)
private def box27686_24_gram137_run0 : Option (Grid 12) := box27686_24_gram137_run0Rows.map Grid.ofRows
private theorem box27686_24_gram137_run0_eq : (box27686_24_gram136_left.bind (run row27686Orientation.signs 16 0x71a9a9b8ba81a940b198b1939873b39887a39873a341987087a380a3a471a341)) = box27686_24_gram137_run0 := by decide +kernel

private theorem box27686_24_gram137_run : box27686_24_gram136_left.bind (run row27686Orientation.signs 16 0x71a9a9b8ba81a940b198b1939873b39887a39873a341987087a380a3a471a341) = box27686_24_gram137_run0 :=
  box27686_24_gram137_run0_eq

def box27686_24_gram137 : Tree 12 := .close 16 0x71a9a9b8ba81a940b198b1939873b39887a39873a341987087a380a3a471a341
private theorem box27686_24_gram137_checked : box27686_24_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram137_run (by decide +kernel)

private def box27686_24_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram136_right.bind (run row27686Orientation.signs 10 0x71a9a9b8ba81b198b193b3989873981087a3a371))).map Grid.toRows)
private def box27686_24_gram138_run0 : Option (Grid 12) := box27686_24_gram138_run0Rows.map Grid.ofRows
private theorem box27686_24_gram138_run0_eq : (box27686_24_gram136_right.bind (run row27686Orientation.signs 10 0x71a9a9b8ba81b198b193b3989873981087a3a371)) = box27686_24_gram138_run0 := by decide +kernel

private theorem box27686_24_gram138_run : box27686_24_gram136_right.bind (run row27686Orientation.signs 10 0x71a9a9b8ba81b198b193b3989873981087a3a371) = box27686_24_gram138_run0 :=
  box27686_24_gram138_run0_eq

def box27686_24_gram138 : Tree 12 := .close 10 0x71a9a9b8ba81b198b193b3989873981087a3a371
private theorem box27686_24_gram138_checked : box27686_24_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram136_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram138_run (by decide +kernel)

def box27686_24_gram136 : Tree 12 := .split 12 0x9073809197409173a0414031974098109173907343717031 1 10 (151587809946824) box27686_24_gram137 box27686_24_gram138
private theorem box27686_24_gram136_checked : box27686_24_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram136_run box27686_24_gram136_left_eq box27686_24_gram136_right_eq box27686_24_gram137_checked box27686_24_gram138_checked

private def box27686_24_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram135_right.bind (run row27686Orientation.signs 10 0x80738793917390739870974087a3907350737031))).map Grid.toRows)
private def box27686_24_gram139_run0 : Option (Grid 12) := box27686_24_gram139_run0Rows.map Grid.ofRows
private theorem box27686_24_gram139_run0_eq : (box27686_24_gram135_right.bind (run row27686Orientation.signs 10 0x80738793917390739870974087a3907350737031)) = box27686_24_gram139_run0 := by decide +kernel

private theorem box27686_24_gram139_run : box27686_24_gram135_right.bind (run row27686Orientation.signs 10 0x80738793917390739870974087a3907350737031) = box27686_24_gram139_run0 :=
  box27686_24_gram139_run0_eq

private def box27686_24_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram139_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram139_left : Option (Grid 12) := box27686_24_gram139_leftRows.map Grid.ofRows
private theorem box27686_24_gram139_left_eq : splitChild? row27686Orientation.signs box27686_24_gram139_run0 0 0 1 10 (151587809946824) false = box27686_24_gram139_left := by decide +kernel

private def box27686_24_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram139_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram139_right : Option (Grid 12) := box27686_24_gram139_rightRows.map Grid.ofRows
private theorem box27686_24_gram139_right_eq : splitChild? row27686Orientation.signs box27686_24_gram139_run0 0 0 1 10 (151587809946824) true = box27686_24_gram139_right := by decide +kernel

private def box27686_24_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram139_left.bind (run row27686Orientation.signs 32 0xb791b731b3a971a991a7a397b197b1a5917497a3b783b573a341a490b3a9a9b8b7a8b783ba81b198b1939873a940b39887a39873a341a041987087a375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram140_run0 : Option (Grid 12) := box27686_24_gram140_run0Rows.map Grid.ofRows
private theorem box27686_24_gram140_run0_eq : (box27686_24_gram139_left.bind (run row27686Orientation.signs 32 0xb791b731b3a971a991a7a397b197b1a5917497a3b783b573a341a490b3a9a9b8b7a8b783ba81b198b1939873a940b39887a39873a341a041987087a375a1a471a051a341)) = box27686_24_gram140_run0 := by decide +kernel

private def box27686_24_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram140_run0.bind (run row27686Orientation.signs 2 0xb791b731))).map Grid.toRows)
private def box27686_24_gram140_run32 : Option (Grid 12) := box27686_24_gram140_run32Rows.map Grid.ofRows
private theorem box27686_24_gram140_run32_eq : (box27686_24_gram140_run0.bind (run row27686Orientation.signs 2 0xb791b731)) = box27686_24_gram140_run32 := by decide +kernel

private theorem box27686_24_gram140_run : box27686_24_gram139_left.bind (run row27686Orientation.signs 34 0xb791b731b3a971a991a7a397b197b1a5917497a3b783b573a341a490b3a9a9b8b7a8b783ba81b198b1939873a940b39887a39873a341a041987087a375a1a471a051a341) = box27686_24_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb791b731b3a971a991a7a397b197b1a5917497a3b783b573a341a490b3a9a9b8b7a8b783ba81b198b1939873a940b39887a39873a341a041987087a375a1a471a051a341 box27686_24_gram140_run0_eq (box27686_24_gram140_run32_eq)

def box27686_24_gram140 : Tree 12 := .close 34 0xb791b731b3a971a991a7a397b197b1a5917497a3b783b573a341a490b3a9a9b8b7a8b783ba81b198b1939873a940b39887a39873a341a041987087a375a1a471a051a341
private theorem box27686_24_gram140_checked : box27686_24_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram140_run (by decide +kernel)

private def box27686_24_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram139_right.bind (run row27686Orientation.signs 15 0x73a9a9b8ba81b198b1939873a940b39887a39873a341987087a3a451a341))).map Grid.toRows)
private def box27686_24_gram141_run0 : Option (Grid 12) := box27686_24_gram141_run0Rows.map Grid.ofRows
private theorem box27686_24_gram141_run0_eq : (box27686_24_gram139_right.bind (run row27686Orientation.signs 15 0x73a9a9b8ba81b198b1939873a940b39887a39873a341987087a3a451a341)) = box27686_24_gram141_run0 := by decide +kernel

private theorem box27686_24_gram141_run : box27686_24_gram139_right.bind (run row27686Orientation.signs 15 0x73a9a9b8ba81b198b1939873a940b39887a39873a341987087a3a451a341) = box27686_24_gram141_run0 :=
  box27686_24_gram141_run0_eq

def box27686_24_gram141 : Tree 12 := .close 15 0x73a9a9b8ba81b198b1939873a940b39887a39873a341987087a3a451a341
private theorem box27686_24_gram141_checked : box27686_24_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram141_run (by decide +kernel)

def box27686_24_gram139 : Tree 12 := .split 10 0x80738793917390739870974087a3907350737031 1 10 (151587809946824) box27686_24_gram140 box27686_24_gram141
private theorem box27686_24_gram139_checked : box27686_24_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram139_run box27686_24_gram139_left_eq box27686_24_gram139_right_eq box27686_24_gram140_checked box27686_24_gram141_checked

def box27686_24_gram135 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-39662924370312) box27686_24_gram136 box27686_24_gram139
private theorem box27686_24_gram135_checked : box27686_24_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram135_run box27686_24_gram135_left_eq box27686_24_gram135_right_eq box27686_24_gram136_checked box27686_24_gram139_checked

def box27686_24_gram127 : Tree 12 := .split 7 0x9740a94173417031403143719741 1 10 (140224205541154) box27686_24_gram128 box27686_24_gram135
private theorem box27686_24_gram127_checked : box27686_24_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram127_run box27686_24_gram127_left_eq box27686_24_gram127_right_eq box27686_24_gram128_checked box27686_24_gram135_checked

private def box27686_24_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram126_right.bind (run row27686Orientation.signs 14 0x879384939831917397409140a971a941974173414031914343717031))).map Grid.toRows)
private def box27686_24_gram142_run0 : Option (Grid 12) := box27686_24_gram142_run0Rows.map Grid.ofRows
private theorem box27686_24_gram142_run0_eq : (box27686_24_gram126_right.bind (run row27686Orientation.signs 14 0x879384939831917397409140a971a941974173414031914343717031)) = box27686_24_gram142_run0 := by decide +kernel

private theorem box27686_24_gram142_run : box27686_24_gram126_right.bind (run row27686Orientation.signs 14 0x879384939831917397409140a971a941974173414031914343717031) = box27686_24_gram142_run0 :=
  box27686_24_gram142_run0_eq

private def box27686_24_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram142_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram142_left : Option (Grid 12) := box27686_24_gram142_leftRows.map Grid.ofRows
private theorem box27686_24_gram142_left_eq : splitChild? row27686Orientation.signs box27686_24_gram142_run0 0 0 1 10 (140224205541154) false = box27686_24_gram142_left := by decide +kernel

private def box27686_24_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram142_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram142_right : Option (Grid 12) := box27686_24_gram142_rightRows.map Grid.ofRows
private theorem box27686_24_gram142_right_eq : splitChild? row27686Orientation.signs box27686_24_gram142_run0 0 0 1 10 (140224205541154) true = box27686_24_gram142_right := by decide +kernel

private theorem box27686_24_gram143_run : box27686_24_gram142_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram142_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram142_left

private def box27686_24_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram142_left 0 0 1 7 (-128860601135486) false).map Grid.toRows)
private def box27686_24_gram143_left : Option (Grid 12) := box27686_24_gram143_leftRows.map Grid.ofRows
private theorem box27686_24_gram143_left_eq : splitChild? row27686Orientation.signs box27686_24_gram142_left 0 0 1 7 (-128860601135486) false = box27686_24_gram143_left := by decide +kernel

private def box27686_24_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram142_left 0 0 1 7 (-128860601135486) true).map Grid.toRows)
private def box27686_24_gram143_right : Option (Grid 12) := box27686_24_gram143_rightRows.map Grid.ofRows
private theorem box27686_24_gram143_right_eq : splitChild? row27686Orientation.signs box27686_24_gram142_left 0 0 1 7 (-128860601135486) true = box27686_24_gram143_right := by decide +kernel

private def box27686_24_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram143_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_24_gram144_run0 : Option (Grid 12) := box27686_24_gram144_run0Rows.map Grid.ofRows
private theorem box27686_24_gram144_run0_eq : (box27686_24_gram143_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031)) = box27686_24_gram144_run0 := by decide +kernel

private theorem box27686_24_gram144_run : box27686_24_gram143_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031) = box27686_24_gram144_run0 :=
  box27686_24_gram144_run0_eq

def box27686_24_gram144 : Tree 12 := .close 8 0x73a887939871974087a3a37173417031
private theorem box27686_24_gram144_checked : box27686_24_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram144_run (by decide +kernel)

private def box27686_24_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram143_right.bind (run row27686Orientation.signs 11 0x73a88793a37173a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_24_gram145_run0 : Option (Grid 12) := box27686_24_gram145_run0Rows.map Grid.ofRows
private theorem box27686_24_gram145_run0_eq : (box27686_24_gram143_right.bind (run row27686Orientation.signs 11 0x73a88793a37173a887939871974087a3a37173417031)) = box27686_24_gram145_run0 := by decide +kernel

private theorem box27686_24_gram145_run : box27686_24_gram143_right.bind (run row27686Orientation.signs 11 0x73a88793a37173a887939871974087a3a37173417031) = box27686_24_gram145_run0 :=
  box27686_24_gram145_run0_eq

def box27686_24_gram145 : Tree 12 := .close 11 0x73a88793a37173a887939871974087a3a37173417031
private theorem box27686_24_gram145_checked : box27686_24_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram145_run (by decide +kernel)

def box27686_24_gram143 : Tree 12 := .split 0 0x0 1 7 (-128860601135486) box27686_24_gram144 box27686_24_gram145
private theorem box27686_24_gram143_checked : box27686_24_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram143_run box27686_24_gram143_left_eq box27686_24_gram143_right_eq box27686_24_gram144_checked box27686_24_gram145_checked

private def box27686_24_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram142_right.bind (run row27686Orientation.signs 11 0x984087938493984080a380918471a04187a3a471a371))).map Grid.toRows)
private def box27686_24_gram146_run0 : Option (Grid 12) := box27686_24_gram146_run0Rows.map Grid.ofRows
private theorem box27686_24_gram146_run0_eq : (box27686_24_gram142_right.bind (run row27686Orientation.signs 11 0x984087938493984080a380918471a04187a3a471a371)) = box27686_24_gram146_run0 := by decide +kernel

private theorem box27686_24_gram146_run : box27686_24_gram142_right.bind (run row27686Orientation.signs 11 0x984087938493984080a380918471a04187a3a471a371) = box27686_24_gram146_run0 :=
  box27686_24_gram146_run0_eq

private def box27686_24_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram146_run0 0 0 1 7 (-128860601135486) false).map Grid.toRows)
private def box27686_24_gram146_left : Option (Grid 12) := box27686_24_gram146_leftRows.map Grid.ofRows
private theorem box27686_24_gram146_left_eq : splitChild? row27686Orientation.signs box27686_24_gram146_run0 0 0 1 7 (-128860601135486) false = box27686_24_gram146_left := by decide +kernel

private def box27686_24_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram146_run0 0 0 1 7 (-128860601135486) true).map Grid.toRows)
private def box27686_24_gram146_right : Option (Grid 12) := box27686_24_gram146_rightRows.map Grid.ofRows
private theorem box27686_24_gram146_right_eq : splitChild? row27686Orientation.signs box27686_24_gram146_run0 0 0 1 7 (-128860601135486) true = box27686_24_gram146_right := by decide +kernel

private def box27686_24_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram146_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b753b7813270b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a94087a375a1a37143717341))).map Grid.toRows)
private def box27686_24_gram147_run0 : Option (Grid 12) := box27686_24_gram147_run0Rows.map Grid.ofRows
private theorem box27686_24_gram147_run0_eq : (box27686_24_gram146_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b753b7813270b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a94087a375a1a37143717341)) = box27686_24_gram147_run0 := by decide +kernel

private theorem box27686_24_gram147_run : box27686_24_gram146_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b753b7813270b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a94087a375a1a37143717341) = box27686_24_gram147_run0 :=
  box27686_24_gram147_run0_eq

def box27686_24_gram147 : Tree 12 := .close 29 0x52b6b265b573b2735273b753b7813270b3a9a9b8b7a8ba81b1988793b193a973987391739740b398987370314031a94087a375a1a37143717341
private theorem box27686_24_gram147_checked : box27686_24_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram146_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram147_run (by decide +kernel)

private def box27686_24_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram146_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b571b3a9a9b8b7a8a9739873b5735273ba81b78132709740b398b198b1848793b19398739173817370319740b39887a3987375a1a3715371734197317031))).map Grid.toRows)
private def box27686_24_gram148_run0 : Option (Grid 12) := box27686_24_gram148_run0Rows.map Grid.ofRows
private theorem box27686_24_gram148_run0_eq : (box27686_24_gram146_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b571b3a9a9b8b7a8a9739873b5735273ba81b78132709740b398b198b1848793b19398739173817370319740b39887a3987375a1a3715371734197317031)) = box27686_24_gram148_run0 := by decide +kernel

private def box27686_24_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram148_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273))).map Grid.toRows)
private def box27686_24_gram148_run32 : Option (Grid 12) := box27686_24_gram148_run32Rows.map Grid.ofRows
private theorem box27686_24_gram148_run32_eq : (box27686_24_gram148_run0.bind (run row27686Orientation.signs 3 0x52b6b573b273)) = box27686_24_gram148_run32 := by decide +kernel

private theorem box27686_24_gram148_run : box27686_24_gram146_right.bind (run row27686Orientation.signs 35 0x52b6b573b273b753b571b3a9a9b8b7a8a9739873b5735273ba81b78132709740b398b198b1848793b19398739173817370319740b39887a3987375a1a3715371734197317031) = box27686_24_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b573b273b753b571b3a9a9b8b7a8a9739873b5735273ba81b78132709740b398b198b1848793b19398739173817370319740b39887a3987375a1a3715371734197317031 box27686_24_gram148_run0_eq (box27686_24_gram148_run32_eq)

def box27686_24_gram148 : Tree 12 := .close 35 0x52b6b573b273b753b571b3a9a9b8b7a8a9739873b5735273ba81b78132709740b398b198b1848793b19398739173817370319740b39887a3987375a1a3715371734197317031
private theorem box27686_24_gram148_checked : box27686_24_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram146_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram148_run (by decide +kernel)

def box27686_24_gram146 : Tree 12 := .split 11 0x984087938493984080a380918471a04187a3a471a371 1 7 (-128860601135486) box27686_24_gram147 box27686_24_gram148
private theorem box27686_24_gram146_checked : box27686_24_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram146_run box27686_24_gram146_left_eq box27686_24_gram146_right_eq box27686_24_gram147_checked box27686_24_gram148_checked

def box27686_24_gram142 : Tree 12 := .split 14 0x879384939831917397409140a971a941974173414031914343717031 1 10 (140224205541154) box27686_24_gram143 box27686_24_gram146
private theorem box27686_24_gram142_checked : box27686_24_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram126_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram142_run box27686_24_gram142_left_eq box27686_24_gram142_right_eq box27686_24_gram143_checked box27686_24_gram146_checked

def box27686_24_gram126 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-140224205541156) box27686_24_gram127 box27686_24_gram142
private theorem box27686_24_gram126_checked : box27686_24_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram116_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram126_run box27686_24_gram126_left_eq box27686_24_gram126_right_eq box27686_24_gram127_checked box27686_24_gram142_checked

def box27686_24_gram116 : Tree 12 := .split 0 0x0 1 7 (-162951414352495) box27686_24_gram117 box27686_24_gram126
private theorem box27686_24_gram116_checked : box27686_24_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram116_run box27686_24_gram116_left_eq box27686_24_gram116_right_eq box27686_24_gram117_checked box27686_24_gram126_checked

private def box27686_24_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram115_right.bind (run row27686Orientation.signs 8 0xb1a887a375a381a371a380a3a351a031))).map Grid.toRows)
private def box27686_24_gram149_run0 : Option (Grid 12) := box27686_24_gram149_run0Rows.map Grid.ofRows
private theorem box27686_24_gram149_run0_eq : (box27686_24_gram115_right.bind (run row27686Orientation.signs 8 0xb1a887a375a381a371a380a3a351a031)) = box27686_24_gram149_run0 := by decide +kernel

private theorem box27686_24_gram149_run : box27686_24_gram115_right.bind (run row27686Orientation.signs 8 0xb1a887a375a381a371a380a3a351a031) = box27686_24_gram149_run0 :=
  box27686_24_gram149_run0_eq

private def box27686_24_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram149_run0 0 0 1 7 (-168246188507759) false).map Grid.toRows)
private def box27686_24_gram149_left : Option (Grid 12) := box27686_24_gram149_leftRows.map Grid.ofRows
private theorem box27686_24_gram149_left_eq : splitChild? row27686Orientation.signs box27686_24_gram149_run0 0 0 1 7 (-168246188507759) false = box27686_24_gram149_left := by decide +kernel

private def box27686_24_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram149_run0 0 0 1 7 (-168246188507759) true).map Grid.toRows)
private def box27686_24_gram149_right : Option (Grid 12) := box27686_24_gram149_rightRows.map Grid.ofRows
private theorem box27686_24_gram149_right_eq : splitChild? row27686Orientation.signs box27686_24_gram149_run0 0 0 1 7 (-168246188507759) true = box27686_24_gram149_right := by decide +kernel

private def box27686_24_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram149_left.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341a0417321702160219870a47021709740823071307310321061a580a38793a0739073807195417341a04170219870a47091702170974071304375a47154717041))).map Grid.toRows)
private def box27686_24_gram150_run0 : Option (Grid 12) := box27686_24_gram150_run0Rows.map Grid.ofRows
private theorem box27686_24_gram150_run0_eq : (box27686_24_gram149_left.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341a0417321702160219870a47021709740823071307310321061a580a38793a0739073807195417341a04170219870a47091702170974071304375a47154717041)) = box27686_24_gram150_run0 := by decide +kernel

private def box27686_24_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram150_run0.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341))).map Grid.toRows)
private def box27686_24_gram150_run32 : Option (Grid 12) := box27686_24_gram150_run32Rows.map Grid.ofRows
private theorem box27686_24_gram150_run32_eq : (box27686_24_gram150_run0.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341)) = box27686_24_gram150_run32 := by decide +kernel

private def box27686_24_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram150_run32.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451))).map Grid.toRows)
private def box27686_24_gram150_run64 : Option (Grid 12) := box27686_24_gram150_run64Rows.map Grid.ofRows
private theorem box27686_24_gram150_run64_eq : (box27686_24_gram150_run32.bind (run row27686Orientation.signs 32 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451)) = box27686_24_gram150_run64 := by decide +kernel

private def box27686_24_gram150_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram150_run64.bind (run row27686Orientation.signs 16 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130))).map Grid.toRows)
private def box27686_24_gram150_run96 : Option (Grid 12) := box27686_24_gram150_run96Rows.map Grid.ofRows
private theorem box27686_24_gram150_run96_eq : (box27686_24_gram150_run64.bind (run row27686Orientation.signs 16 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130)) = box27686_24_gram150_run96 := by decide +kernel

private theorem box27686_24_gram150_run : box27686_24_gram149_left.bind (run row27686Orientation.signs 112 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341a0417321702160219870a47021709740823071307310321061a580a38793a0739073807195417341a04170219870a47091702170974071304375a47154717041) = box27686_24_gram150_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341a0417321702160219870a47021709740823071307310321061a580a38793a0739073807195417341a04170219870a47091702170974071304375a47154717041 box27686_24_gram150_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341 box27686_24_gram150_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451 box27686_24_gram150_run64_eq (box27686_24_gram150_run96_eq)))

def box27686_24_gram150 : Tree 12 := .close 112 0x975395b2b59275a1b2819271827152717541b5218170217097409140a1307130521073a8b1a8b19881a795b650a4b19487a380a38793928390839673b573957352739173a0737653b792b49275a1b2815471927182714271327180714071a451a35175417341a041b72173216321532170219870a4702170974091408230a130713063203210b39880a38793b19392839173a073907382713271807140717341a0417321702160219870a47021709740823071307310321061a580a38793a0739073807195417341a04170219870a47091702170974071304375a47154717041
private theorem box27686_24_gram150_checked : box27686_24_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram150_run (by decide +kernel)

private def box27686_24_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram149_right.bind (run row27686Orientation.signs 9 0x917397409741703191434371734143755471))).map Grid.toRows)
private def box27686_24_gram151_run0 : Option (Grid 12) := box27686_24_gram151_run0Rows.map Grid.ofRows
private theorem box27686_24_gram151_run0_eq : (box27686_24_gram149_right.bind (run row27686Orientation.signs 9 0x917397409741703191434371734143755471)) = box27686_24_gram151_run0 := by decide +kernel

private theorem box27686_24_gram151_run : box27686_24_gram149_right.bind (run row27686Orientation.signs 9 0x917397409741703191434371734143755471) = box27686_24_gram151_run0 :=
  box27686_24_gram151_run0_eq

private def box27686_24_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram151_run0 0 0 1 10 (185678623163833) false).map Grid.toRows)
private def box27686_24_gram151_left : Option (Grid 12) := box27686_24_gram151_leftRows.map Grid.ofRows
private theorem box27686_24_gram151_left_eq : splitChild? row27686Orientation.signs box27686_24_gram151_run0 0 0 1 10 (185678623163833) false = box27686_24_gram151_left := by decide +kernel

private def box27686_24_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram151_run0 0 0 1 10 (185678623163833) true).map Grid.toRows)
private def box27686_24_gram151_right : Option (Grid 12) := box27686_24_gram151_rightRows.map Grid.ofRows
private theorem box27686_24_gram151_right_eq : splitChild? row27686Orientation.signs box27686_24_gram151_run0 0 0 1 10 (185678623163833) true = box27686_24_gram151_right := by decide +kernel

private def box27686_24_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram151_left.bind (run row27686Orientation.signs 14 0x84a780a387938493a031981087a380a380a1a341a471a451a931a031))).map Grid.toRows)
private def box27686_24_gram152_run0 : Option (Grid 12) := box27686_24_gram152_run0Rows.map Grid.ofRows
private theorem box27686_24_gram152_run0_eq : (box27686_24_gram151_left.bind (run row27686Orientation.signs 14 0x84a780a387938493a031981087a380a380a1a341a471a451a931a031)) = box27686_24_gram152_run0 := by decide +kernel

private theorem box27686_24_gram152_run : box27686_24_gram151_left.bind (run row27686Orientation.signs 14 0x84a780a387938493a031981087a380a380a1a341a471a451a931a031) = box27686_24_gram152_run0 :=
  box27686_24_gram152_run0_eq

private def box27686_24_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram152_run0 0 0 1 7 (-148166366774052) false).map Grid.toRows)
private def box27686_24_gram152_left : Option (Grid 12) := box27686_24_gram152_leftRows.map Grid.ofRows
private theorem box27686_24_gram152_left_eq : splitChild? row27686Orientation.signs box27686_24_gram152_run0 0 0 1 7 (-148166366774052) false = box27686_24_gram152_left := by decide +kernel

private def box27686_24_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram152_run0 0 0 1 7 (-148166366774052) true).map Grid.toRows)
private def box27686_24_gram152_right : Option (Grid 12) := box27686_24_gram152_rightRows.map Grid.ofRows
private theorem box27686_24_gram152_right_eq : splitChild? row27686Orientation.signs box27686_24_gram152_run0 0 0 1 7 (-148166366774052) true = box27686_24_gram152_right := by decide +kernel

private def box27686_24_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram152_left.bind (run row27686Orientation.signs 25 0x73a9a9b8a973ba81b198b193b39898739173974087a39073a341703140319870974087a38793907380734371874173417031))).map Grid.toRows)
private def box27686_24_gram153_run0 : Option (Grid 12) := box27686_24_gram153_run0Rows.map Grid.ofRows
private theorem box27686_24_gram153_run0_eq : (box27686_24_gram152_left.bind (run row27686Orientation.signs 25 0x73a9a9b8a973ba81b198b193b39898739173974087a39073a341703140319870974087a38793907380734371874173417031)) = box27686_24_gram153_run0 := by decide +kernel

private theorem box27686_24_gram153_run : box27686_24_gram152_left.bind (run row27686Orientation.signs 25 0x73a9a9b8a973ba81b198b193b39898739173974087a39073a341703140319870974087a38793907380734371874173417031) = box27686_24_gram153_run0 :=
  box27686_24_gram153_run0_eq

def box27686_24_gram153 : Tree 12 := .close 25 0x73a9a9b8a973ba81b198b193b39898739173974087a39073a341703140319870974087a38793907380734371874173417031
private theorem box27686_24_gram153_checked : box27686_24_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram152_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram153_run (by decide +kernel)

private def box27686_24_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram152_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a3b573a341a490b3a9a9b8b7a8ba9890838091ba81b1988793b193a973987391739740b39890839873a0738091703140319740981087a381a3a983917375a1a371437173417031))).map Grid.toRows)
private def box27686_24_gram154_run0 : Option (Grid 12) := box27686_24_gram154_run0Rows.map Grid.ofRows
private theorem box27686_24_gram154_run0_eq : (box27686_24_gram152_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a3b573a341a490b3a9a9b8b7a8ba9890838091ba81b1988793b193a973987391739740b39890839873a0738091703140319740981087a381a3a983917375a1a371437173417031)) = box27686_24_gram154_run0 := by decide +kernel

private def box27686_24_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram154_run0.bind (run row27686Orientation.signs 9 0x803181b9b1a5917497a391a3b573a341a490))).map Grid.toRows)
private def box27686_24_gram154_run32 : Option (Grid 12) := box27686_24_gram154_run32Rows.map Grid.ofRows
private theorem box27686_24_gram154_run32_eq : (box27686_24_gram154_run0.bind (run row27686Orientation.signs 9 0x803181b9b1a5917497a391a3b573a341a490)) = box27686_24_gram154_run32 := by decide +kernel

private theorem box27686_24_gram154_run : box27686_24_gram152_right.bind (run row27686Orientation.signs 41 0x803181b9b1a5917497a391a3b573a341a490b3a9a9b8b7a8ba9890838091ba81b1988793b193a973987391739740b39890839873a0738091703140319740981087a381a3a983917375a1a371437173417031) = box27686_24_gram154_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x803181b9b1a5917497a391a3b573a341a490b3a9a9b8b7a8ba9890838091ba81b1988793b193a973987391739740b39890839873a0738091703140319740981087a381a3a983917375a1a371437173417031 box27686_24_gram154_run0_eq (box27686_24_gram154_run32_eq)

def box27686_24_gram154 : Tree 12 := .close 41 0x803181b9b1a5917497a391a3b573a341a490b3a9a9b8b7a8ba9890838091ba81b1988793b193a973987391739740b39890839873a0738091703140319740981087a381a3a983917375a1a371437173417031
private theorem box27686_24_gram154_checked : box27686_24_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram152_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram154_run (by decide +kernel)

def box27686_24_gram152 : Tree 12 := .split 14 0x84a780a387938493a031981087a380a380a1a341a471a451a931a031 1 7 (-148166366774052) box27686_24_gram153 box27686_24_gram154
private theorem box27686_24_gram152_checked : box27686_24_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram151_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram152_run box27686_24_gram152_left_eq box27686_24_gram152_right_eq box27686_24_gram153_checked box27686_24_gram154_checked

private def box27686_24_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram151_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram155_run0 : Option (Grid 12) := box27686_24_gram155_run0Rows.map Grid.ofRows
private theorem box27686_24_gram155_run0_eq : (box27686_24_gram151_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram155_run0 := by decide +kernel

private theorem box27686_24_gram155_run : box27686_24_gram151_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram155_run0 :=
  box27686_24_gram155_run0_eq

def box27686_24_gram155 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram155_checked : box27686_24_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram151_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram155_run (by decide +kernel)

def box27686_24_gram151 : Tree 12 := .split 9 0x917397409741703191434371734143755471 1 10 (185678623163833) box27686_24_gram152 box27686_24_gram155
private theorem box27686_24_gram151_checked : box27686_24_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram151_run box27686_24_gram151_left_eq box27686_24_gram151_right_eq box27686_24_gram152_checked box27686_24_gram155_checked

def box27686_24_gram149 : Tree 12 := .split 8 0xb1a887a375a381a371a380a3a351a031 1 7 (-168246188507759) box27686_24_gram150 box27686_24_gram151
private theorem box27686_24_gram149_checked : box27686_24_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram149_run box27686_24_gram149_left_eq box27686_24_gram149_right_eq box27686_24_gram150_checked box27686_24_gram151_checked

def box27686_24_gram115 : Tree 12 := .split 2 0x75a3a073 1 10 (162951414352494) box27686_24_gram116 box27686_24_gram149
theorem box27686_24_gram115_checked : box27686_24_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram115_run box27686_24_gram115_left_eq box27686_24_gram115_right_eq box27686_24_gram116_checked box27686_24_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
