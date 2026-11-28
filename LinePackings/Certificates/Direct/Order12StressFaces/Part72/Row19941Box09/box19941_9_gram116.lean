module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_9_gram116_run : box19941_9_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram2_right

private def box19941_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram2_right 0 0 4 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram116_left : Option (Grid 12) := box19941_9_gram116_leftRows.map Grid.ofRows
private theorem box19941_9_gram116_left_eq : splitChild? row19941Orientation.signs box19941_9_gram2_right 0 0 4 11 (158837298165003) false = box19941_9_gram116_left := by decide +kernel

private def box19941_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram2_right 0 0 4 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram116_right : Option (Grid 12) := box19941_9_gram116_rightRows.map Grid.ofRows
private theorem box19941_9_gram116_right_eq : splitChild? row19941Orientation.signs box19941_9_gram2_right 0 0 4 11 (158837298165003) true = box19941_9_gram116_right := by decide +kernel

private theorem box19941_9_gram117_run : box19941_9_gram116_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram116_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram116_left

private def box19941_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram116_left 0 0 1 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram117_left : Option (Grid 12) := box19941_9_gram117_leftRows.map Grid.ofRows
private theorem box19941_9_gram117_left_eq : splitChild? row19941Orientation.signs box19941_9_gram116_left 0 0 1 11 (65241769148657) false = box19941_9_gram117_left := by decide +kernel

private def box19941_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram116_left 0 0 1 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram117_right : Option (Grid 12) := box19941_9_gram117_rightRows.map Grid.ofRows
private theorem box19941_9_gram117_right_eq : splitChild? row19941Orientation.signs box19941_9_gram116_left 0 0 1 11 (65241769148657) true = box19941_9_gram117_right := by decide +kernel

private def box19941_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram117_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_9_gram118_run0 : Option (Grid 12) := box19941_9_gram118_run0Rows.map Grid.ofRows
private theorem box19941_9_gram118_run0_eq : (box19941_9_gram117_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_9_gram118_run0 := by decide +kernel

private theorem box19941_9_gram118_run : box19941_9_gram117_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_9_gram118_run0 :=
  box19941_9_gram118_run0_eq

private def box19941_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram118_run0 0 0 3 11 (-158837298165004) false).map Grid.toRows)
private def box19941_9_gram118_left : Option (Grid 12) := box19941_9_gram118_leftRows.map Grid.ofRows
private theorem box19941_9_gram118_left_eq : splitChild? row19941Orientation.signs box19941_9_gram118_run0 0 0 3 11 (-158837298165004) false = box19941_9_gram118_left := by decide +kernel

private def box19941_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram118_run0 0 0 3 11 (-158837298165004) true).map Grid.toRows)
private def box19941_9_gram118_right : Option (Grid 12) := box19941_9_gram118_rightRows.map Grid.ofRows
private theorem box19941_9_gram118_right_eq : splitChild? row19941Orientation.signs box19941_9_gram118_run0 0 0 3 11 (-158837298165004) true = box19941_9_gram118_right := by decide +kernel

private def box19941_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram118_left.bind (run row19941Orientation.signs 2 0xb1a7b731))).map Grid.toRows)
private def box19941_9_gram119_run0 : Option (Grid 12) := box19941_9_gram119_run0Rows.map Grid.ofRows
private theorem box19941_9_gram119_run0_eq : (box19941_9_gram118_left.bind (run row19941Orientation.signs 2 0xb1a7b731)) = box19941_9_gram119_run0 := by decide +kernel

private theorem box19941_9_gram119_run : box19941_9_gram118_left.bind (run row19941Orientation.signs 2 0xb1a7b731) = box19941_9_gram119_run0 :=
  box19941_9_gram119_run0_eq

def box19941_9_gram119 : Tree 12 := .close 2 0xb1a7b731
private theorem box19941_9_gram119_checked : box19941_9_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram118_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram119_run (by decide +kernel)

private theorem box19941_9_gram120_run : box19941_9_gram118_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram118_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram118_right

private def box19941_9_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram118_right 0 0 1 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram120_left : Option (Grid 12) := box19941_9_gram120_leftRows.map Grid.ofRows
private theorem box19941_9_gram120_left_eq : splitChild? row19941Orientation.signs box19941_9_gram118_right 0 0 1 11 (41842886894570) false = box19941_9_gram120_left := by decide +kernel

private def box19941_9_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram118_right 0 0 1 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram120_right : Option (Grid 12) := box19941_9_gram120_rightRows.map Grid.ofRows
private theorem box19941_9_gram120_right_eq : splitChild? row19941Orientation.signs box19941_9_gram118_right 0 0 1 11 (41842886894570) true = box19941_9_gram120_right := by decide +kernel

private def box19941_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram120_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731))).map Grid.toRows)
private def box19941_9_gram121_run0 : Option (Grid 12) := box19941_9_gram121_run0Rows.map Grid.ofRows
private theorem box19941_9_gram121_run0_eq : (box19941_9_gram120_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731)) = box19941_9_gram121_run0 := by decide +kernel

private theorem box19941_9_gram121_run : box19941_9_gram120_left.bind (run row19941Orientation.signs 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731) = box19941_9_gram121_run0 :=
  box19941_9_gram121_run0_eq

def box19941_9_gram121 : Tree 12 := .close 24 0xb4a774b5b7a4b74343b774b5b7a474b5b475b7a474b5b47575b4b7a175ba74ba74b5a1b47532a5b154b172b1b7a1b731
private theorem box19941_9_gram121_checked : box19941_9_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram121_run (by decide +kernel)

private def box19941_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram120_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_9_gram122_run0 : Option (Grid 12) := box19941_9_gram122_run0Rows.map Grid.ofRows
private theorem box19941_9_gram122_run0_eq : (box19941_9_gram120_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731)) = box19941_9_gram122_run0 := by decide +kernel

private theorem box19941_9_gram122_run : box19941_9_gram120_right.bind (run row19941Orientation.signs 8 0xb471b74174ba71baa1b4b7a474b1b731) = box19941_9_gram122_run0 :=
  box19941_9_gram122_run0_eq

def box19941_9_gram122 : Tree 12 := .close 8 0xb471b74174ba71baa1b4b7a474b1b731
private theorem box19941_9_gram122_checked : box19941_9_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram122_run (by decide +kernel)

def box19941_9_gram120 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram121 box19941_9_gram122
private theorem box19941_9_gram120_checked : box19941_9_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram120_run box19941_9_gram120_left_eq box19941_9_gram120_right_eq box19941_9_gram121_checked box19941_9_gram122_checked

def box19941_9_gram118 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-158837298165004) box19941_9_gram119 box19941_9_gram120
private theorem box19941_9_gram118_checked : box19941_9_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram118_run box19941_9_gram118_left_eq box19941_9_gram118_right_eq box19941_9_gram119_checked box19941_9_gram120_checked

private def box19941_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram117_right.bind (run row19941Orientation.signs 13 0xb17474b1b471b74174ba71baa1b7b174b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_9_gram123_run0 : Option (Grid 12) := box19941_9_gram123_run0Rows.map Grid.ofRows
private theorem box19941_9_gram123_run0_eq : (box19941_9_gram117_right.bind (run row19941Orientation.signs 13 0xb17474b1b471b74174ba71baa1b7b174b74174ba71baa1b4b731)) = box19941_9_gram123_run0 := by decide +kernel

private theorem box19941_9_gram123_run : box19941_9_gram117_right.bind (run row19941Orientation.signs 13 0xb17474b1b471b74174ba71baa1b7b174b74174ba71baa1b4b731) = box19941_9_gram123_run0 :=
  box19941_9_gram123_run0_eq

def box19941_9_gram123 : Tree 12 := .close 13 0xb17474b1b471b74174ba71baa1b7b174b74174ba71baa1b4b731
private theorem box19941_9_gram123_checked : box19941_9_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram123_run (by decide +kernel)

def box19941_9_gram117 : Tree 12 := .split 0 0x0 1 11 (65241769148657) box19941_9_gram118 box19941_9_gram123
private theorem box19941_9_gram117_checked : box19941_9_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram117_run box19941_9_gram117_left_eq box19941_9_gram117_right_eq box19941_9_gram118_checked box19941_9_gram123_checked

private def box19941_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram116_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4))).map Grid.toRows)
private def box19941_9_gram124_run0 : Option (Grid 12) := box19941_9_gram124_run0Rows.map Grid.ofRows
private theorem box19941_9_gram124_run0_eq : (box19941_9_gram116_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4)) = box19941_9_gram124_run0 := by decide +kernel

private theorem box19941_9_gram124_run : box19941_9_gram116_right.bind (run row19941Orientation.signs 2 0xb9a4b1a4) = box19941_9_gram124_run0 :=
  box19941_9_gram124_run0_eq

private def box19941_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram124_run0 0 0 3 11 (-158837298165004) false).map Grid.toRows)
private def box19941_9_gram124_left : Option (Grid 12) := box19941_9_gram124_leftRows.map Grid.ofRows
private theorem box19941_9_gram124_left_eq : splitChild? row19941Orientation.signs box19941_9_gram124_run0 0 0 3 11 (-158837298165004) false = box19941_9_gram124_left := by decide +kernel

private def box19941_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram124_run0 0 0 3 11 (-158837298165004) true).map Grid.toRows)
private def box19941_9_gram124_right : Option (Grid 12) := box19941_9_gram124_rightRows.map Grid.ofRows
private theorem box19941_9_gram124_right_eq : splitChild? row19941Orientation.signs box19941_9_gram124_run0 0 0 3 11 (-158837298165004) true = box19941_9_gram124_right := by decide +kernel

private def box19941_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram124_left.bind (run row19941Orientation.signs 15 0x725454b34273725342534372427172514251754174ba43b993b854b3b731))).map Grid.toRows)
private def box19941_9_gram125_run0 : Option (Grid 12) := box19941_9_gram125_run0Rows.map Grid.ofRows
private theorem box19941_9_gram125_run0_eq : (box19941_9_gram124_left.bind (run row19941Orientation.signs 15 0x725454b34273725342534372427172514251754174ba43b993b854b3b731)) = box19941_9_gram125_run0 := by decide +kernel

private theorem box19941_9_gram125_run : box19941_9_gram124_left.bind (run row19941Orientation.signs 15 0x725454b34273725342534372427172514251754174ba43b993b854b3b731) = box19941_9_gram125_run0 :=
  box19941_9_gram125_run0_eq

def box19941_9_gram125 : Tree 12 := .close 15 0x725454b34273725342534372427172514251754174ba43b993b854b3b731
private theorem box19941_9_gram125_checked : box19941_9_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram125_run (by decide +kernel)

private theorem box19941_9_gram126_run : box19941_9_gram124_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram124_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram124_right

private def box19941_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram124_right 0 0 1 11 (68954196944254) false).map Grid.toRows)
private def box19941_9_gram126_left : Option (Grid 12) := box19941_9_gram126_leftRows.map Grid.ofRows
private theorem box19941_9_gram126_left_eq : splitChild? row19941Orientation.signs box19941_9_gram124_right 0 0 1 11 (68954196944254) false = box19941_9_gram126_left := by decide +kernel

private def box19941_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram124_right 0 0 1 11 (68954196944254) true).map Grid.toRows)
private def box19941_9_gram126_right : Option (Grid 12) := box19941_9_gram126_rightRows.map Grid.ofRows
private theorem box19941_9_gram126_right_eq : splitChild? row19941Orientation.signs box19941_9_gram124_right 0 0 1 11 (68954196944254) true = box19941_9_gram126_right := by decide +kernel

private def box19941_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram126_left.bind (run row19941Orientation.signs 5 0x84b054b1b251b051b731))).map Grid.toRows)
private def box19941_9_gram127_run0 : Option (Grid 12) := box19941_9_gram127_run0Rows.map Grid.ofRows
private theorem box19941_9_gram127_run0_eq : (box19941_9_gram126_left.bind (run row19941Orientation.signs 5 0x84b054b1b251b051b731)) = box19941_9_gram127_run0 := by decide +kernel

private theorem box19941_9_gram127_run : box19941_9_gram126_left.bind (run row19941Orientation.signs 5 0x84b054b1b251b051b731) = box19941_9_gram127_run0 :=
  box19941_9_gram127_run0_eq

private def box19941_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram127_run0 0 0 4 11 (182236180419090) false).map Grid.toRows)
private def box19941_9_gram127_left : Option (Grid 12) := box19941_9_gram127_leftRows.map Grid.ofRows
private theorem box19941_9_gram127_left_eq : splitChild? row19941Orientation.signs box19941_9_gram127_run0 0 0 4 11 (182236180419090) false = box19941_9_gram127_left := by decide +kernel

private def box19941_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram127_run0 0 0 4 11 (182236180419090) true).map Grid.toRows)
private def box19941_9_gram127_right : Option (Grid 12) := box19941_9_gram127_rightRows.map Grid.ofRows
private theorem box19941_9_gram127_right_eq : splitChild? row19941Orientation.signs box19941_9_gram127_run0 0 0 4 11 (182236180419090) true = box19941_9_gram127_right := by decide +kernel

private def box19941_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram127_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4))).map Grid.toRows)
private def box19941_9_gram128_run0 : Option (Grid 12) := box19941_9_gram128_run0Rows.map Grid.ofRows
private theorem box19941_9_gram128_run0_eq : (box19941_9_gram127_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4)) = box19941_9_gram128_run0 := by decide +kernel

private theorem box19941_9_gram128_run : box19941_9_gram127_left.bind (run row19941Orientation.signs 10 0xb754b783753274b172b1b7a17541874074baa1b4) = box19941_9_gram128_run0 :=
  box19941_9_gram128_run0_eq

def box19941_9_gram128 : Tree 12 := .close 10 0xb754b783753274b172b1b7a17541874074baa1b4
private theorem box19941_9_gram128_checked : box19941_9_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram128_run (by decide +kernel)

private def box19941_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram127_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_9_gram129_run0 : Option (Grid 12) := box19941_9_gram129_run0Rows.map Grid.ofRows
private theorem box19941_9_gram129_run0_eq : (box19941_9_gram127_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_9_gram129_run0 := by decide +kernel

private theorem box19941_9_gram129_run : box19941_9_gram127_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_9_gram129_run0 :=
  box19941_9_gram129_run0_eq

def box19941_9_gram129 : Tree 12 := .close 1 0xb084
private theorem box19941_9_gram129_checked : box19941_9_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram129_run (by decide +kernel)

def box19941_9_gram127 : Tree 12 := .split 5 0x84b054b1b251b051b731 4 11 (182236180419090) box19941_9_gram128 box19941_9_gram129
private theorem box19941_9_gram127_checked : box19941_9_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram126_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram127_run box19941_9_gram127_left_eq box19941_9_gram127_right_eq box19941_9_gram128_checked box19941_9_gram129_checked

private def box19941_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram126_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_9_gram130_run0 : Option (Grid 12) := box19941_9_gram130_run0Rows.map Grid.ofRows
private theorem box19941_9_gram130_run0_eq : (box19941_9_gram126_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731)) = box19941_9_gram130_run0 := by decide +kernel

private theorem box19941_9_gram130_run : box19941_9_gram126_right.bind (run row19941Orientation.signs 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731) = box19941_9_gram130_run0 :=
  box19941_9_gram130_run0_eq

def box19941_9_gram130 : Tree 12 := .close 9 0x41baa1b7b7a4b7a1b74174ba71baa1b4b731
private theorem box19941_9_gram130_checked : box19941_9_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram130_run (by decide +kernel)

def box19941_9_gram126 : Tree 12 := .split 0 0x0 1 11 (68954196944254) box19941_9_gram127 box19941_9_gram130
private theorem box19941_9_gram126_checked : box19941_9_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram126_run box19941_9_gram126_left_eq box19941_9_gram126_right_eq box19941_9_gram127_checked box19941_9_gram130_checked

def box19941_9_gram124 : Tree 12 := .split 2 0xb9a4b1a4 3 11 (-158837298165004) box19941_9_gram125 box19941_9_gram126
private theorem box19941_9_gram124_checked : box19941_9_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram124_run box19941_9_gram124_left_eq box19941_9_gram124_right_eq box19941_9_gram125_checked box19941_9_gram126_checked

def box19941_9_gram116 : Tree 12 := .split 0 0x0 4 11 (158837298165003) box19941_9_gram117 box19941_9_gram124
theorem box19941_9_gram116_checked : box19941_9_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram116_run box19941_9_gram116_left_eq box19941_9_gram116_right_eq box19941_9_gram117_checked box19941_9_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
