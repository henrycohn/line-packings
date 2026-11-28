module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram197_run : box27686_10_gram196_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram196_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram196_left

private def box27686_10_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram196_left 0 0 1 7 (-65692610834926) false).map Grid.toRows)
private def box27686_10_gram197_left : Option (Grid 12) := box27686_10_gram197_leftRows.map Grid.ofRows
private theorem box27686_10_gram197_left_eq : splitChild? row27686Orientation.signs box27686_10_gram196_left 0 0 1 7 (-65692610834926) false = box27686_10_gram197_left := by decide +kernel

private def box27686_10_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram196_left 0 0 1 7 (-65692610834926) true).map Grid.toRows)
private def box27686_10_gram197_right : Option (Grid 12) := box27686_10_gram197_rightRows.map Grid.ofRows
private theorem box27686_10_gram197_right_eq : splitChild? row27686Orientation.signs box27686_10_gram196_left 0 0 1 7 (-65692610834926) true = box27686_10_gram197_right := by decide +kernel

private theorem box27686_10_gram198_run : box27686_10_gram197_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram197_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram197_left

private def box27686_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram197_left 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram198_left : Option (Grid 12) := box27686_10_gram198_leftRows.map Grid.ofRows
private theorem box27686_10_gram198_left_eq : splitChild? row27686Orientation.signs box27686_10_gram197_left 0 0 1 10 (65692610834925) false = box27686_10_gram198_left := by decide +kernel

private def box27686_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram197_left 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram198_right : Option (Grid 12) := box27686_10_gram198_rightRows.map Grid.ofRows
private theorem box27686_10_gram198_right_eq : splitChild? row27686Orientation.signs box27686_10_gram197_left 0 0 1 10 (65692610834925) true = box27686_10_gram198_right := by decide +kernel

private def box27686_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram198_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_10_gram199_run0 : Option (Grid 12) := box27686_10_gram199_run0Rows.map Grid.ofRows
private theorem box27686_10_gram199_run0_eq : (box27686_10_gram198_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_10_gram199_run0 := by decide +kernel

private theorem box27686_10_gram199_run : box27686_10_gram198_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_10_gram199_run0 :=
  box27686_10_gram199_run0_eq

private def box27686_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram199_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram199_left : Option (Grid 12) := box27686_10_gram199_leftRows.map Grid.ofRows
private theorem box27686_10_gram199_left_eq : splitChild? row27686Orientation.signs box27686_10_gram199_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram199_left := by decide +kernel

private def box27686_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram199_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram199_right : Option (Grid 12) := box27686_10_gram199_rightRows.map Grid.ofRows
private theorem box27686_10_gram199_right_eq : splitChild? row27686Orientation.signs box27686_10_gram199_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram199_right := by decide +kernel

private def box27686_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram199_left.bind (run row27686Orientation.signs 4 0x43a784a787a18731))).map Grid.toRows)
private def box27686_10_gram200_run0 : Option (Grid 12) := box27686_10_gram200_run0Rows.map Grid.ofRows
private theorem box27686_10_gram200_run0_eq : (box27686_10_gram199_left.bind (run row27686Orientation.signs 4 0x43a784a787a18731)) = box27686_10_gram200_run0 := by decide +kernel

private theorem box27686_10_gram200_run : box27686_10_gram199_left.bind (run row27686Orientation.signs 4 0x43a784a787a18731) = box27686_10_gram200_run0 :=
  box27686_10_gram200_run0_eq

private def box27686_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram200_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram200_left : Option (Grid 12) := box27686_10_gram200_leftRows.map Grid.ofRows
private theorem box27686_10_gram200_left_eq : splitChild? row27686Orientation.signs box27686_10_gram200_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram200_left := by decide +kernel

private def box27686_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram200_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram200_right : Option (Grid 12) := box27686_10_gram200_rightRows.map Grid.ofRows
private theorem box27686_10_gram200_right_eq : splitChild? row27686Orientation.signs box27686_10_gram200_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram200_right := by decide +kernel

private def box27686_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram200_left.bind (run row27686Orientation.signs 5 0x71434381847143717341))).map Grid.toRows)
private def box27686_10_gram201_run0 : Option (Grid 12) := box27686_10_gram201_run0Rows.map Grid.ofRows
private theorem box27686_10_gram201_run0_eq : (box27686_10_gram200_left.bind (run row27686Orientation.signs 5 0x71434381847143717341)) = box27686_10_gram201_run0 := by decide +kernel

private theorem box27686_10_gram201_run : box27686_10_gram200_left.bind (run row27686Orientation.signs 5 0x71434381847143717341) = box27686_10_gram201_run0 :=
  box27686_10_gram201_run0_eq

def box27686_10_gram201 : Tree 12 := .close 5 0x71434381847143717341
private theorem box27686_10_gram201_checked : box27686_10_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram201_run (by decide +kernel)

private def box27686_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram200_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031))).map Grid.toRows)
private def box27686_10_gram202_run0 : Option (Grid 12) := box27686_10_gram202_run0Rows.map Grid.ofRows
private theorem box27686_10_gram202_run0_eq : (box27686_10_gram200_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031)) = box27686_10_gram202_run0 := by decide +kernel

private theorem box27686_10_gram202_run : box27686_10_gram200_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031) = box27686_10_gram202_run0 :=
  box27686_10_gram202_run0_eq

def box27686_10_gram202 : Tree 12 := .close 7 0x8073804343818471437173417031
private theorem box27686_10_gram202_checked : box27686_10_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram202_run (by decide +kernel)

def box27686_10_gram200 : Tree 12 := .split 4 0x43a784a787a18731 1 7 (-89047139133546) box27686_10_gram201 box27686_10_gram202
private theorem box27686_10_gram200_checked : box27686_10_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram200_run box27686_10_gram200_left_eq box27686_10_gram200_right_eq box27686_10_gram201_checked box27686_10_gram202_checked

private def box27686_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram199_right.bind (run row27686Orientation.signs 4 0x7032327070327031))).map Grid.toRows)
private def box27686_10_gram203_run0 : Option (Grid 12) := box27686_10_gram203_run0Rows.map Grid.ofRows
private theorem box27686_10_gram203_run0_eq : (box27686_10_gram199_right.bind (run row27686Orientation.signs 4 0x7032327070327031)) = box27686_10_gram203_run0 := by decide +kernel

private theorem box27686_10_gram203_run : box27686_10_gram199_right.bind (run row27686Orientation.signs 4 0x7032327070327031) = box27686_10_gram203_run0 :=
  box27686_10_gram203_run0_eq

private def box27686_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram203_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram203_left : Option (Grid 12) := box27686_10_gram203_leftRows.map Grid.ofRows
private theorem box27686_10_gram203_left_eq : splitChild? row27686Orientation.signs box27686_10_gram203_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram203_left := by decide +kernel

private def box27686_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram203_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram203_right : Option (Grid 12) := box27686_10_gram203_rightRows.map Grid.ofRows
private theorem box27686_10_gram203_right_eq : splitChild? row27686Orientation.signs box27686_10_gram203_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram203_right := by decide +kernel

private def box27686_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram203_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_10_gram204_run0 : Option (Grid 12) := box27686_10_gram204_run0Rows.map Grid.ofRows
private theorem box27686_10_gram204_run0_eq : (box27686_10_gram203_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_10_gram204_run0 := by decide +kernel

private theorem box27686_10_gram204_run : box27686_10_gram203_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_10_gram204_run0 :=
  box27686_10_gram204_run0_eq

def box27686_10_gram204 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_10_gram204_checked : box27686_10_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram203_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram204_run (by decide +kernel)

private def box27686_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram203_right.bind (run row27686Orientation.signs 26 0x9730732097107094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031))).map Grid.toRows)
private def box27686_10_gram205_run0 : Option (Grid 12) := box27686_10_gram205_run0Rows.map Grid.ofRows
private theorem box27686_10_gram205_run0_eq : (box27686_10_gram203_right.bind (run row27686Orientation.signs 26 0x9730732097107094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031)) = box27686_10_gram205_run0 := by decide +kernel

private theorem box27686_10_gram205_run : box27686_10_gram203_right.bind (run row27686Orientation.signs 26 0x9730732097107094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031) = box27686_10_gram205_run0 :=
  box27686_10_gram205_run0_eq

def box27686_10_gram205 : Tree 12 := .close 26 0x9730732097107094917490749783908398738073703287a1987197417341327043a7a3879174817387a1a471a371973187317031
private theorem box27686_10_gram205_checked : box27686_10_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram205_run (by decide +kernel)

def box27686_10_gram203 : Tree 12 := .split 4 0x7032327070327031 1 7 (-89047139133546) box27686_10_gram204 box27686_10_gram205
private theorem box27686_10_gram203_checked : box27686_10_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram203_run box27686_10_gram203_left_eq box27686_10_gram203_right_eq box27686_10_gram204_checked box27686_10_gram205_checked

def box27686_10_gram199 : Tree 12 := .split 1 0xa471 3 7 (-58657111847735) box27686_10_gram200 box27686_10_gram203
private theorem box27686_10_gram199_checked : box27686_10_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram199_run box27686_10_gram199_left_eq box27686_10_gram199_right_eq box27686_10_gram200_checked box27686_10_gram203_checked

private def box27686_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram198_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_10_gram206_run0 : Option (Grid 12) := box27686_10_gram206_run0Rows.map Grid.ofRows
private theorem box27686_10_gram206_run0_eq : (box27686_10_gram198_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram206_run0 := by decide +kernel

private theorem box27686_10_gram206_run : box27686_10_gram198_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram206_run0 :=
  box27686_10_gram206_run0_eq

private def box27686_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram206_left : Option (Grid 12) := box27686_10_gram206_leftRows.map Grid.ofRows
private theorem box27686_10_gram206_left_eq : splitChild? row27686Orientation.signs box27686_10_gram206_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram206_left := by decide +kernel

private def box27686_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram206_right : Option (Grid 12) := box27686_10_gram206_rightRows.map Grid.ofRows
private theorem box27686_10_gram206_right_eq : splitChild? row27686Orientation.signs box27686_10_gram206_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram206_right := by decide +kernel

private theorem box27686_10_gram207_run : box27686_10_gram206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram206_left

private def box27686_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram207_left : Option (Grid 12) := box27686_10_gram207_leftRows.map Grid.ofRows
private theorem box27686_10_gram207_left_eq : splitChild? row27686Orientation.signs box27686_10_gram206_left 0 0 1 7 (-89047139133546) false = box27686_10_gram207_left := by decide +kernel

private def box27686_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram207_right : Option (Grid 12) := box27686_10_gram207_rightRows.map Grid.ofRows
private theorem box27686_10_gram207_right_eq : splitChild? row27686Orientation.signs box27686_10_gram206_left 0 0 1 7 (-89047139133546) true = box27686_10_gram207_right := by decide +kernel

private def box27686_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram207_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371))).map Grid.toRows)
private def box27686_10_gram208_run0 : Option (Grid 12) := box27686_10_gram208_run0Rows.map Grid.ofRows
private theorem box27686_10_gram208_run0_eq : (box27686_10_gram207_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371)) = box27686_10_gram208_run0 := by decide +kernel

private theorem box27686_10_gram208_run : box27686_10_gram207_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371) = box27686_10_gram208_run0 :=
  box27686_10_gram208_run0_eq

def box27686_10_gram208 : Tree 12 := .close 5 0x754375a1547153714371
private theorem box27686_10_gram208_checked : box27686_10_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram208_run (by decide +kernel)

private def box27686_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram207_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_10_gram209_run0 : Option (Grid 12) := box27686_10_gram209_run0Rows.map Grid.ofRows
private theorem box27686_10_gram209_run0_eq : (box27686_10_gram207_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_10_gram209_run0 := by decide +kernel

private theorem box27686_10_gram209_run : box27686_10_gram207_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_10_gram209_run0 :=
  box27686_10_gram209_run0_eq

def box27686_10_gram209 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_10_gram209_checked : box27686_10_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram209_run (by decide +kernel)

def box27686_10_gram207 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram208 box27686_10_gram209
private theorem box27686_10_gram207_checked : box27686_10_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram207_run box27686_10_gram207_left_eq box27686_10_gram207_right_eq box27686_10_gram208_checked box27686_10_gram209_checked

private theorem box27686_10_gram210_run : box27686_10_gram206_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram206_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram206_right

private def box27686_10_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram210_left : Option (Grid 12) := box27686_10_gram210_leftRows.map Grid.ofRows
private theorem box27686_10_gram210_left_eq : splitChild? row27686Orientation.signs box27686_10_gram206_right 0 0 1 7 (-89047139133546) false = box27686_10_gram210_left := by decide +kernel

private def box27686_10_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram206_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram210_right : Option (Grid 12) := box27686_10_gram210_rightRows.map Grid.ofRows
private theorem box27686_10_gram210_right_eq : splitChild? row27686Orientation.signs box27686_10_gram206_right 0 0 1 7 (-89047139133546) true = box27686_10_gram210_right := by decide +kernel

private def box27686_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram210_left.bind (run row27686Orientation.signs 4 0x7143437143755471))).map Grid.toRows)
private def box27686_10_gram211_run0 : Option (Grid 12) := box27686_10_gram211_run0Rows.map Grid.ofRows
private theorem box27686_10_gram211_run0_eq : (box27686_10_gram210_left.bind (run row27686Orientation.signs 4 0x7143437143755471)) = box27686_10_gram211_run0 := by decide +kernel

private theorem box27686_10_gram211_run : box27686_10_gram210_left.bind (run row27686Orientation.signs 4 0x7143437143755471) = box27686_10_gram211_run0 :=
  box27686_10_gram211_run0_eq

def box27686_10_gram211 : Tree 12 := .close 4 0x7143437143755471
private theorem box27686_10_gram211_checked : box27686_10_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram211_run (by decide +kernel)

private def box27686_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram210_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371))).map Grid.toRows)
private def box27686_10_gram212_run0 : Option (Grid 12) := box27686_10_gram212_run0Rows.map Grid.ofRows
private theorem box27686_10_gram212_run0_eq : (box27686_10_gram210_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371)) = box27686_10_gram212_run0 := by decide +kernel

private theorem box27686_10_gram212_run : box27686_10_gram210_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371) = box27686_10_gram212_run0 :=
  box27686_10_gram212_run0_eq

def box27686_10_gram212 : Tree 12 := .close 5 0x3174437143a7a471a371
private theorem box27686_10_gram212_checked : box27686_10_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram212_run (by decide +kernel)

def box27686_10_gram210 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram211 box27686_10_gram212
private theorem box27686_10_gram210_checked : box27686_10_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram210_run box27686_10_gram210_left_eq box27686_10_gram210_right_eq box27686_10_gram211_checked box27686_10_gram212_checked

def box27686_10_gram206 : Tree 12 := .split 1 0x75a1 3 7 (-58657111847735) box27686_10_gram207 box27686_10_gram210
private theorem box27686_10_gram206_checked : box27686_10_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram206_run box27686_10_gram206_left_eq box27686_10_gram206_right_eq box27686_10_gram207_checked box27686_10_gram210_checked

def box27686_10_gram198 : Tree 12 := .split 0 0x0 1 10 (65692610834925) box27686_10_gram199 box27686_10_gram206
private theorem box27686_10_gram198_checked : box27686_10_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram198_run box27686_10_gram198_left_eq box27686_10_gram198_right_eq box27686_10_gram199_checked box27686_10_gram206_checked

private def box27686_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram197_right.bind (run row27686Orientation.signs 5 0x21307032327070327031))).map Grid.toRows)
private def box27686_10_gram213_run0 : Option (Grid 12) := box27686_10_gram213_run0Rows.map Grid.ofRows
private theorem box27686_10_gram213_run0_eq : (box27686_10_gram197_right.bind (run row27686Orientation.signs 5 0x21307032327070327031)) = box27686_10_gram213_run0 := by decide +kernel

private theorem box27686_10_gram213_run : box27686_10_gram197_right.bind (run row27686Orientation.signs 5 0x21307032327070327031) = box27686_10_gram213_run0 :=
  box27686_10_gram213_run0_eq

private def box27686_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_run0 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram213_left : Option (Grid 12) := box27686_10_gram213_leftRows.map Grid.ofRows
private theorem box27686_10_gram213_left_eq : splitChild? row27686Orientation.signs box27686_10_gram213_run0 0 0 1 10 (65692610834925) false = box27686_10_gram213_left := by decide +kernel

private def box27686_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_run0 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram213_right : Option (Grid 12) := box27686_10_gram213_rightRows.map Grid.ofRows
private theorem box27686_10_gram213_right_eq : splitChild? row27686Orientation.signs box27686_10_gram213_run0 0 0 1 10 (65692610834925) true = box27686_10_gram213_right := by decide +kernel

private theorem box27686_10_gram214_run : box27686_10_gram213_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram213_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram213_left

private def box27686_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_left 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram214_left : Option (Grid 12) := box27686_10_gram214_leftRows.map Grid.ofRows
private theorem box27686_10_gram214_left_eq : splitChild? row27686Orientation.signs box27686_10_gram213_left 0 0 3 7 (-58657111847735) false = box27686_10_gram214_left := by decide +kernel

private def box27686_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_left 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram214_right : Option (Grid 12) := box27686_10_gram214_rightRows.map Grid.ofRows
private theorem box27686_10_gram214_right_eq : splitChild? row27686Orientation.signs box27686_10_gram213_left 0 0 3 7 (-58657111847735) true = box27686_10_gram214_right := by decide +kernel

private def box27686_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram214_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032))).map Grid.toRows)
private def box27686_10_gram215_run0 : Option (Grid 12) := box27686_10_gram215_run0Rows.map Grid.ofRows
private theorem box27686_10_gram215_run0_eq : (box27686_10_gram214_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032)) = box27686_10_gram215_run0 := by decide +kernel

private theorem box27686_10_gram215_run : box27686_10_gram214_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032) = box27686_10_gram215_run0 :=
  box27686_10_gram215_run0_eq

def box27686_10_gram215 : Tree 12 := .close 8 0x70212170213032102173703232707032
private theorem box27686_10_gram215_checked : box27686_10_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram215_run (by decide +kernel)

private def box27686_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram214_right.bind (run row27686Orientation.signs 5 0x73212130321021733270))).map Grid.toRows)
private def box27686_10_gram216_run0 : Option (Grid 12) := box27686_10_gram216_run0Rows.map Grid.ofRows
private theorem box27686_10_gram216_run0_eq : (box27686_10_gram214_right.bind (run row27686Orientation.signs 5 0x73212130321021733270)) = box27686_10_gram216_run0 := by decide +kernel

private theorem box27686_10_gram216_run : box27686_10_gram214_right.bind (run row27686Orientation.signs 5 0x73212130321021733270) = box27686_10_gram216_run0 :=
  box27686_10_gram216_run0_eq

def box27686_10_gram216 : Tree 12 := .close 5 0x73212130321021733270
private theorem box27686_10_gram216_checked : box27686_10_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram216_run (by decide +kernel)

def box27686_10_gram214 : Tree 12 := .split 0 0x0 3 7 (-58657111847735) box27686_10_gram215 box27686_10_gram216
private theorem box27686_10_gram214_checked : box27686_10_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram214_run box27686_10_gram214_left_eq box27686_10_gram214_right_eq box27686_10_gram215_checked box27686_10_gram216_checked

private theorem box27686_10_gram217_run : box27686_10_gram213_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram213_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram213_right

private def box27686_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_right 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram217_left : Option (Grid 12) := box27686_10_gram217_leftRows.map Grid.ofRows
private theorem box27686_10_gram217_left_eq : splitChild? row27686Orientation.signs box27686_10_gram213_right 0 0 3 7 (-58657111847735) false = box27686_10_gram217_left := by decide +kernel

private def box27686_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram213_right 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram217_right : Option (Grid 12) := box27686_10_gram217_rightRows.map Grid.ofRows
private theorem box27686_10_gram217_right_eq : splitChild? row27686Orientation.signs box27686_10_gram213_right 0 0 3 7 (-58657111847735) true = box27686_10_gram217_right := by decide +kernel

private def box27686_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram217_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032))).map Grid.toRows)
private def box27686_10_gram218_run0 : Option (Grid 12) := box27686_10_gram218_run0Rows.map Grid.ofRows
private theorem box27686_10_gram218_run0_eq : (box27686_10_gram217_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032)) = box27686_10_gram218_run0 := by decide +kernel

private theorem box27686_10_gram218_run : box27686_10_gram217_left.bind (run row27686Orientation.signs 8 0x70212170213032102173703232707032) = box27686_10_gram218_run0 :=
  box27686_10_gram218_run0_eq

def box27686_10_gram218 : Tree 12 := .close 8 0x70212170213032102173703232707032
private theorem box27686_10_gram218_checked : box27686_10_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram218_run (by decide +kernel)

private def box27686_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram217_right.bind (run row27686Orientation.signs 5 0x73212130321021733270))).map Grid.toRows)
private def box27686_10_gram219_run0 : Option (Grid 12) := box27686_10_gram219_run0Rows.map Grid.ofRows
private theorem box27686_10_gram219_run0_eq : (box27686_10_gram217_right.bind (run row27686Orientation.signs 5 0x73212130321021733270)) = box27686_10_gram219_run0 := by decide +kernel

private theorem box27686_10_gram219_run : box27686_10_gram217_right.bind (run row27686Orientation.signs 5 0x73212130321021733270) = box27686_10_gram219_run0 :=
  box27686_10_gram219_run0_eq

def box27686_10_gram219 : Tree 12 := .close 5 0x73212130321021733270
private theorem box27686_10_gram219_checked : box27686_10_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram219_run (by decide +kernel)

def box27686_10_gram217 : Tree 12 := .split 0 0x0 3 7 (-58657111847735) box27686_10_gram218 box27686_10_gram219
private theorem box27686_10_gram217_checked : box27686_10_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram217_run box27686_10_gram217_left_eq box27686_10_gram217_right_eq box27686_10_gram218_checked box27686_10_gram219_checked

def box27686_10_gram213 : Tree 12 := .split 5 0x21307032327070327031 1 10 (65692610834925) box27686_10_gram214 box27686_10_gram217
private theorem box27686_10_gram213_checked : box27686_10_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram213_run box27686_10_gram213_left_eq box27686_10_gram213_right_eq box27686_10_gram214_checked box27686_10_gram217_checked

def box27686_10_gram197 : Tree 12 := .split 0 0x0 1 7 (-65692610834926) box27686_10_gram198 box27686_10_gram213
theorem box27686_10_gram197_checked : box27686_10_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram196_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram197_run box27686_10_gram197_left_eq box27686_10_gram197_right_eq box27686_10_gram198_checked box27686_10_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
