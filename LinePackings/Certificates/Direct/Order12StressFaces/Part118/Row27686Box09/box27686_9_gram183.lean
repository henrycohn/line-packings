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
private theorem box27686_9_gram183_run : box27686_9_gram182_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram182_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram182_left

private def box27686_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram182_left 0 0 1 7 (-65241769148658) false).map Grid.toRows)
private def box27686_9_gram183_left : Option (Grid 12) := box27686_9_gram183_leftRows.map Grid.ofRows
private theorem box27686_9_gram183_left_eq : splitChild? row27686Orientation.signs box27686_9_gram182_left 0 0 1 7 (-65241769148658) false = box27686_9_gram183_left := by decide +kernel

private def box27686_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram182_left 0 0 1 7 (-65241769148658) true).map Grid.toRows)
private def box27686_9_gram183_right : Option (Grid 12) := box27686_9_gram183_rightRows.map Grid.ofRows
private theorem box27686_9_gram183_right_eq : splitChild? row27686Orientation.signs box27686_9_gram182_left 0 0 1 7 (-65241769148658) true = box27686_9_gram183_right := by decide +kernel

private theorem box27686_9_gram184_run : box27686_9_gram183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram183_left

private def box27686_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram183_left 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram184_left : Option (Grid 12) := box27686_9_gram184_leftRows.map Grid.ofRows
private theorem box27686_9_gram184_left_eq : splitChild? row27686Orientation.signs box27686_9_gram183_left 0 0 1 10 (65241769148657) false = box27686_9_gram184_left := by decide +kernel

private def box27686_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram183_left 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram184_right : Option (Grid 12) := box27686_9_gram184_rightRows.map Grid.ofRows
private theorem box27686_9_gram184_right_eq : splitChild? row27686Orientation.signs box27686_9_gram183_left 0 0 1 10 (65241769148657) true = box27686_9_gram184_right := by decide +kernel

private def box27686_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram184_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_9_gram185_run0 : Option (Grid 12) := box27686_9_gram185_run0Rows.map Grid.ofRows
private theorem box27686_9_gram185_run0_eq : (box27686_9_gram184_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_9_gram185_run0 := by decide +kernel

private theorem box27686_9_gram185_run : box27686_9_gram184_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_9_gram185_run0 :=
  box27686_9_gram185_run0_eq

private def box27686_9_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram185_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram185_left : Option (Grid 12) := box27686_9_gram185_leftRows.map Grid.ofRows
private theorem box27686_9_gram185_left_eq : splitChild? row27686Orientation.signs box27686_9_gram185_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram185_left := by decide +kernel

private def box27686_9_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram185_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram185_right : Option (Grid 12) := box27686_9_gram185_rightRows.map Grid.ofRows
private theorem box27686_9_gram185_right_eq : splitChild? row27686Orientation.signs box27686_9_gram185_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram185_right := by decide +kernel

private def box27686_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram185_left.bind (run row27686Orientation.signs 8 0x8073734184a743a787a1a37187317031))).map Grid.toRows)
private def box27686_9_gram186_run0 : Option (Grid 12) := box27686_9_gram186_run0Rows.map Grid.ofRows
private theorem box27686_9_gram186_run0_eq : (box27686_9_gram185_left.bind (run row27686Orientation.signs 8 0x8073734184a743a787a1a37187317031)) = box27686_9_gram186_run0 := by decide +kernel

private theorem box27686_9_gram186_run : box27686_9_gram185_left.bind (run row27686Orientation.signs 8 0x8073734184a743a787a1a37187317031) = box27686_9_gram186_run0 :=
  box27686_9_gram186_run0_eq

private def box27686_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram186_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram186_left : Option (Grid 12) := box27686_9_gram186_leftRows.map Grid.ofRows
private theorem box27686_9_gram186_left_eq : splitChild? row27686Orientation.signs box27686_9_gram186_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram186_left := by decide +kernel

private def box27686_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram186_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram186_right : Option (Grid 12) := box27686_9_gram186_rightRows.map Grid.ofRows
private theorem box27686_9_gram186_right_eq : splitChild? row27686Orientation.signs box27686_9_gram186_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram186_right := by decide +kernel

private def box27686_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram186_left.bind (run row27686Orientation.signs 5 0x80434381847143717341))).map Grid.toRows)
private def box27686_9_gram187_run0 : Option (Grid 12) := box27686_9_gram187_run0Rows.map Grid.ofRows
private theorem box27686_9_gram187_run0_eq : (box27686_9_gram186_left.bind (run row27686Orientation.signs 5 0x80434381847143717341)) = box27686_9_gram187_run0 := by decide +kernel

private theorem box27686_9_gram187_run : box27686_9_gram186_left.bind (run row27686Orientation.signs 5 0x80434381847143717341) = box27686_9_gram187_run0 :=
  box27686_9_gram187_run0_eq

def box27686_9_gram187 : Tree 12 := .close 5 0x80434381847143717341
private theorem box27686_9_gram187_checked : box27686_9_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram187_run (by decide +kernel)

private def box27686_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram186_right.bind (run row27686Orientation.signs 6 0x807380438471437173417031))).map Grid.toRows)
private def box27686_9_gram188_run0 : Option (Grid 12) := box27686_9_gram188_run0Rows.map Grid.ofRows
private theorem box27686_9_gram188_run0_eq : (box27686_9_gram186_right.bind (run row27686Orientation.signs 6 0x807380438471437173417031)) = box27686_9_gram188_run0 := by decide +kernel

private theorem box27686_9_gram188_run : box27686_9_gram186_right.bind (run row27686Orientation.signs 6 0x807380438471437173417031) = box27686_9_gram188_run0 :=
  box27686_9_gram188_run0_eq

def box27686_9_gram188 : Tree 12 := .close 6 0x807380438471437173417031
private theorem box27686_9_gram188_checked : box27686_9_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram188_run (by decide +kernel)

def box27686_9_gram186 : Tree 12 := .split 8 0x8073734184a743a787a1a37187317031 1 7 (-88640651402745) box27686_9_gram187 box27686_9_gram188
private theorem box27686_9_gram186_checked : box27686_9_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram186_run box27686_9_gram186_left_eq box27686_9_gram186_right_eq box27686_9_gram187_checked box27686_9_gram188_checked

private def box27686_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram185_right.bind (run row27686Orientation.signs 4 0x2130327070327031))).map Grid.toRows)
private def box27686_9_gram189_run0 : Option (Grid 12) := box27686_9_gram189_run0Rows.map Grid.ofRows
private theorem box27686_9_gram189_run0_eq : (box27686_9_gram185_right.bind (run row27686Orientation.signs 4 0x2130327070327031)) = box27686_9_gram189_run0 := by decide +kernel

private theorem box27686_9_gram189_run : box27686_9_gram185_right.bind (run row27686Orientation.signs 4 0x2130327070327031) = box27686_9_gram189_run0 :=
  box27686_9_gram189_run0_eq

private def box27686_9_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram189_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram189_left : Option (Grid 12) := box27686_9_gram189_leftRows.map Grid.ofRows
private theorem box27686_9_gram189_left_eq : splitChild? row27686Orientation.signs box27686_9_gram189_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram189_left := by decide +kernel

private def box27686_9_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram189_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram189_right : Option (Grid 12) := box27686_9_gram189_rightRows.map Grid.ofRows
private theorem box27686_9_gram189_right_eq : splitChild? row27686Orientation.signs box27686_9_gram189_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram189_right := by decide +kernel

private def box27686_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_9_gram190_run0 : Option (Grid 12) := box27686_9_gram190_run0Rows.map Grid.ofRows
private theorem box27686_9_gram190_run0_eq : (box27686_9_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_9_gram190_run0 := by decide +kernel

private theorem box27686_9_gram190_run : box27686_9_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_9_gram190_run0 :=
  box27686_9_gram190_run0_eq

def box27686_9_gram190 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_9_gram190_checked : box27686_9_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram190_run (by decide +kernel)

private def box27686_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram189_right.bind (run row27686Orientation.signs 19 0x1094917490749783703287a1987197417341321043a7a38791748173217387a1a471a3719731))).map Grid.toRows)
private def box27686_9_gram191_run0 : Option (Grid 12) := box27686_9_gram191_run0Rows.map Grid.ofRows
private theorem box27686_9_gram191_run0_eq : (box27686_9_gram189_right.bind (run row27686Orientation.signs 19 0x1094917490749783703287a1987197417341321043a7a38791748173217387a1a471a3719731)) = box27686_9_gram191_run0 := by decide +kernel

private theorem box27686_9_gram191_run : box27686_9_gram189_right.bind (run row27686Orientation.signs 19 0x1094917490749783703287a1987197417341321043a7a38791748173217387a1a471a3719731) = box27686_9_gram191_run0 :=
  box27686_9_gram191_run0_eq

def box27686_9_gram191 : Tree 12 := .close 19 0x1094917490749783703287a1987197417341321043a7a38791748173217387a1a471a3719731
private theorem box27686_9_gram191_checked : box27686_9_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram191_run (by decide +kernel)

def box27686_9_gram189 : Tree 12 := .split 4 0x2130327070327031 1 7 (-88640651402745) box27686_9_gram190 box27686_9_gram191
private theorem box27686_9_gram189_checked : box27686_9_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram189_run box27686_9_gram189_left_eq box27686_9_gram189_right_eq box27686_9_gram190_checked box27686_9_gram191_checked

def box27686_9_gram185 : Tree 12 := .split 1 0xa471 3 7 (-59145494875108) box27686_9_gram186 box27686_9_gram189
private theorem box27686_9_gram185_checked : box27686_9_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram185_run box27686_9_gram185_left_eq box27686_9_gram185_right_eq box27686_9_gram186_checked box27686_9_gram189_checked

private def box27686_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram184_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram192_run0 : Option (Grid 12) := box27686_9_gram192_run0Rows.map Grid.ofRows
private theorem box27686_9_gram192_run0_eq : (box27686_9_gram184_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram192_run0 := by decide +kernel

private theorem box27686_9_gram192_run : box27686_9_gram184_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram192_run0 :=
  box27686_9_gram192_run0_eq

private def box27686_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram192_left : Option (Grid 12) := box27686_9_gram192_leftRows.map Grid.ofRows
private theorem box27686_9_gram192_left_eq : splitChild? row27686Orientation.signs box27686_9_gram192_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram192_left := by decide +kernel

private def box27686_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram192_right : Option (Grid 12) := box27686_9_gram192_rightRows.map Grid.ofRows
private theorem box27686_9_gram192_right_eq : splitChild? row27686Orientation.signs box27686_9_gram192_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram192_right := by decide +kernel

private theorem box27686_9_gram193_run : box27686_9_gram192_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram192_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram192_left

private def box27686_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram193_left : Option (Grid 12) := box27686_9_gram193_leftRows.map Grid.ofRows
private theorem box27686_9_gram193_left_eq : splitChild? row27686Orientation.signs box27686_9_gram192_left 0 0 1 7 (-88640651402745) false = box27686_9_gram193_left := by decide +kernel

private def box27686_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram193_right : Option (Grid 12) := box27686_9_gram193_rightRows.map Grid.ofRows
private theorem box27686_9_gram193_right_eq : splitChild? row27686Orientation.signs box27686_9_gram192_left 0 0 1 7 (-88640651402745) true = box27686_9_gram193_right := by decide +kernel

private def box27686_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram193_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371))).map Grid.toRows)
private def box27686_9_gram194_run0 : Option (Grid 12) := box27686_9_gram194_run0Rows.map Grid.ofRows
private theorem box27686_9_gram194_run0_eq : (box27686_9_gram193_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371)) = box27686_9_gram194_run0 := by decide +kernel

private theorem box27686_9_gram194_run : box27686_9_gram193_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371) = box27686_9_gram194_run0 :=
  box27686_9_gram194_run0_eq

def box27686_9_gram194 : Tree 12 := .close 5 0x754375a1547153714371
private theorem box27686_9_gram194_checked : box27686_9_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram194_run (by decide +kernel)

private def box27686_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_9_gram195_run0 : Option (Grid 12) := box27686_9_gram195_run0Rows.map Grid.ofRows
private theorem box27686_9_gram195_run0_eq : (box27686_9_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_9_gram195_run0 := by decide +kernel

private theorem box27686_9_gram195_run : box27686_9_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_9_gram195_run0 :=
  box27686_9_gram195_run0_eq

def box27686_9_gram195 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_9_gram195_checked : box27686_9_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram195_run (by decide +kernel)

def box27686_9_gram193 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram194 box27686_9_gram195
private theorem box27686_9_gram193_checked : box27686_9_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram193_run box27686_9_gram193_left_eq box27686_9_gram193_right_eq box27686_9_gram194_checked box27686_9_gram195_checked

private theorem box27686_9_gram196_run : box27686_9_gram192_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram192_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram192_right

private def box27686_9_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram196_left : Option (Grid 12) := box27686_9_gram196_leftRows.map Grid.ofRows
private theorem box27686_9_gram196_left_eq : splitChild? row27686Orientation.signs box27686_9_gram192_right 0 0 1 7 (-88640651402745) false = box27686_9_gram196_left := by decide +kernel

private def box27686_9_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram192_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram196_right : Option (Grid 12) := box27686_9_gram196_rightRows.map Grid.ofRows
private theorem box27686_9_gram196_right_eq : splitChild? row27686Orientation.signs box27686_9_gram192_right 0 0 1 7 (-88640651402745) true = box27686_9_gram196_right := by decide +kernel

private def box27686_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471))).map Grid.toRows)
private def box27686_9_gram197_run0 : Option (Grid 12) := box27686_9_gram197_run0Rows.map Grid.ofRows
private theorem box27686_9_gram197_run0_eq : (box27686_9_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471)) = box27686_9_gram197_run0 := by decide +kernel

private theorem box27686_9_gram197_run : box27686_9_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471) = box27686_9_gram197_run0 :=
  box27686_9_gram197_run0_eq

def box27686_9_gram197 : Tree 12 := .close 4 0x7143437143755471
private theorem box27686_9_gram197_checked : box27686_9_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram197_run (by decide +kernel)

private def box27686_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_9_gram198_run0 : Option (Grid 12) := box27686_9_gram198_run0Rows.map Grid.ofRows
private theorem box27686_9_gram198_run0_eq : (box27686_9_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_9_gram198_run0 := by decide +kernel

private theorem box27686_9_gram198_run : box27686_9_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_9_gram198_run0 :=
  box27686_9_gram198_run0_eq

def box27686_9_gram198 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_9_gram198_checked : box27686_9_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram198_run (by decide +kernel)

def box27686_9_gram196 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram197 box27686_9_gram198
private theorem box27686_9_gram196_checked : box27686_9_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram196_run box27686_9_gram196_left_eq box27686_9_gram196_right_eq box27686_9_gram197_checked box27686_9_gram198_checked

def box27686_9_gram192 : Tree 12 := .split 1 0x75a1 3 7 (-59145494875108) box27686_9_gram193 box27686_9_gram196
private theorem box27686_9_gram192_checked : box27686_9_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram192_run box27686_9_gram192_left_eq box27686_9_gram192_right_eq box27686_9_gram193_checked box27686_9_gram196_checked

def box27686_9_gram184 : Tree 12 := .split 0 0x0 1 10 (65241769148657) box27686_9_gram185 box27686_9_gram192
private theorem box27686_9_gram184_checked : box27686_9_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram184_run box27686_9_gram184_left_eq box27686_9_gram184_right_eq box27686_9_gram185_checked box27686_9_gram192_checked

private def box27686_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram183_right.bind (run row27686Orientation.signs 4 0x2130703232707031))).map Grid.toRows)
private def box27686_9_gram199_run0 : Option (Grid 12) := box27686_9_gram199_run0Rows.map Grid.ofRows
private theorem box27686_9_gram199_run0_eq : (box27686_9_gram183_right.bind (run row27686Orientation.signs 4 0x2130703232707031)) = box27686_9_gram199_run0 := by decide +kernel

private theorem box27686_9_gram199_run : box27686_9_gram183_right.bind (run row27686Orientation.signs 4 0x2130703232707031) = box27686_9_gram199_run0 :=
  box27686_9_gram199_run0_eq

private def box27686_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram199_run0 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram199_left : Option (Grid 12) := box27686_9_gram199_leftRows.map Grid.ofRows
private theorem box27686_9_gram199_left_eq : splitChild? row27686Orientation.signs box27686_9_gram199_run0 0 0 1 10 (65241769148657) false = box27686_9_gram199_left := by decide +kernel

private def box27686_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram199_run0 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram199_right : Option (Grid 12) := box27686_9_gram199_rightRows.map Grid.ofRows
private theorem box27686_9_gram199_right_eq : splitChild? row27686Orientation.signs box27686_9_gram199_run0 0 0 1 10 (65241769148657) true = box27686_9_gram199_right := by decide +kernel

private def box27686_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram199_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_9_gram200_run0 : Option (Grid 12) := box27686_9_gram200_run0Rows.map Grid.ofRows
private theorem box27686_9_gram200_run0_eq : (box27686_9_gram199_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_9_gram200_run0 := by decide +kernel

private theorem box27686_9_gram200_run : box27686_9_gram199_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_9_gram200_run0 :=
  box27686_9_gram200_run0_eq

private def box27686_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram200_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram200_left : Option (Grid 12) := box27686_9_gram200_leftRows.map Grid.ofRows
private theorem box27686_9_gram200_left_eq : splitChild? row27686Orientation.signs box27686_9_gram200_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram200_left := by decide +kernel

private def box27686_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram200_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram200_right : Option (Grid 12) := box27686_9_gram200_rightRows.map Grid.ofRows
private theorem box27686_9_gram200_right_eq : splitChild? row27686Orientation.signs box27686_9_gram200_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram200_right := by decide +kernel

private def box27686_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram200_left.bind (run row27686Orientation.signs 12 0x217021303210217370323270213032102187827370323270))).map Grid.toRows)
private def box27686_9_gram201_run0 : Option (Grid 12) := box27686_9_gram201_run0Rows.map Grid.ofRows
private theorem box27686_9_gram201_run0_eq : (box27686_9_gram200_left.bind (run row27686Orientation.signs 12 0x217021303210217370323270213032102187827370323270)) = box27686_9_gram201_run0 := by decide +kernel

private theorem box27686_9_gram201_run : box27686_9_gram200_left.bind (run row27686Orientation.signs 12 0x217021303210217370323270213032102187827370323270) = box27686_9_gram201_run0 :=
  box27686_9_gram201_run0_eq

def box27686_9_gram201 : Tree 12 := .close 12 0x217021303210217370323270213032102187827370323270
private theorem box27686_9_gram201_checked : box27686_9_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram201_run (by decide +kernel)

private def box27686_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram200_right.bind (run row27686Orientation.signs 5 0x73212130321021733270))).map Grid.toRows)
private def box27686_9_gram202_run0 : Option (Grid 12) := box27686_9_gram202_run0Rows.map Grid.ofRows
private theorem box27686_9_gram202_run0_eq : (box27686_9_gram200_right.bind (run row27686Orientation.signs 5 0x73212130321021733270)) = box27686_9_gram202_run0 := by decide +kernel

private theorem box27686_9_gram202_run : box27686_9_gram200_right.bind (run row27686Orientation.signs 5 0x73212130321021733270) = box27686_9_gram202_run0 :=
  box27686_9_gram202_run0_eq

def box27686_9_gram202 : Tree 12 := .close 5 0x73212130321021733270
private theorem box27686_9_gram202_checked : box27686_9_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram202_run (by decide +kernel)

def box27686_9_gram200 : Tree 12 := .split 1 0x87a1 3 7 (-59145494875108) box27686_9_gram201 box27686_9_gram202
private theorem box27686_9_gram200_checked : box27686_9_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram200_run box27686_9_gram200_left_eq box27686_9_gram200_right_eq box27686_9_gram201_checked box27686_9_gram202_checked

private theorem box27686_9_gram203_run : box27686_9_gram199_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram199_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram199_right

private def box27686_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram199_right 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram203_left : Option (Grid 12) := box27686_9_gram203_leftRows.map Grid.ofRows
private theorem box27686_9_gram203_left_eq : splitChild? row27686Orientation.signs box27686_9_gram199_right 0 0 3 7 (-59145494875108) false = box27686_9_gram203_left := by decide +kernel

private def box27686_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram199_right 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram203_right : Option (Grid 12) := box27686_9_gram203_rightRows.map Grid.ofRows
private theorem box27686_9_gram203_right_eq : splitChild? row27686Orientation.signs box27686_9_gram199_right 0 0 3 7 (-59145494875108) true = box27686_9_gram203_right := by decide +kernel

private def box27686_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram203_left.bind (run row27686Orientation.signs 9 0x702121702130321021737032327070323270))).map Grid.toRows)
private def box27686_9_gram204_run0 : Option (Grid 12) := box27686_9_gram204_run0Rows.map Grid.ofRows
private theorem box27686_9_gram204_run0_eq : (box27686_9_gram203_left.bind (run row27686Orientation.signs 9 0x702121702130321021737032327070323270)) = box27686_9_gram204_run0 := by decide +kernel

private theorem box27686_9_gram204_run : box27686_9_gram203_left.bind (run row27686Orientation.signs 9 0x702121702130321021737032327070323270) = box27686_9_gram204_run0 :=
  box27686_9_gram204_run0_eq

def box27686_9_gram204 : Tree 12 := .close 9 0x702121702130321021737032327070323270
private theorem box27686_9_gram204_checked : box27686_9_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram203_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram204_run (by decide +kernel)

private def box27686_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram203_right.bind (run row27686Orientation.signs 5 0x73212130321021733270))).map Grid.toRows)
private def box27686_9_gram205_run0 : Option (Grid 12) := box27686_9_gram205_run0Rows.map Grid.ofRows
private theorem box27686_9_gram205_run0_eq : (box27686_9_gram203_right.bind (run row27686Orientation.signs 5 0x73212130321021733270)) = box27686_9_gram205_run0 := by decide +kernel

private theorem box27686_9_gram205_run : box27686_9_gram203_right.bind (run row27686Orientation.signs 5 0x73212130321021733270) = box27686_9_gram205_run0 :=
  box27686_9_gram205_run0_eq

def box27686_9_gram205 : Tree 12 := .close 5 0x73212130321021733270
private theorem box27686_9_gram205_checked : box27686_9_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram205_run (by decide +kernel)

def box27686_9_gram203 : Tree 12 := .split 0 0x0 3 7 (-59145494875108) box27686_9_gram204 box27686_9_gram205
private theorem box27686_9_gram203_checked : box27686_9_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram203_run box27686_9_gram203_left_eq box27686_9_gram203_right_eq box27686_9_gram204_checked box27686_9_gram205_checked

def box27686_9_gram199 : Tree 12 := .split 4 0x2130703232707031 1 10 (65241769148657) box27686_9_gram200 box27686_9_gram203
private theorem box27686_9_gram199_checked : box27686_9_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram199_run box27686_9_gram199_left_eq box27686_9_gram199_right_eq box27686_9_gram200_checked box27686_9_gram203_checked

def box27686_9_gram183 : Tree 12 := .split 0 0x0 1 7 (-65241769148658) box27686_9_gram184 box27686_9_gram199
theorem box27686_9_gram183_checked : box27686_9_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram183_run box27686_9_gram183_left_eq box27686_9_gram183_right_eq box27686_9_gram184_checked box27686_9_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
