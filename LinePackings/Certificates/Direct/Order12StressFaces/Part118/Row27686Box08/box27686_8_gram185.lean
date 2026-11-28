module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram185_run : box27686_8_gram184_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram184_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram184_left

private def box27686_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram184_left 0 0 1 7 (-64791291125861) false).map Grid.toRows)
private def box27686_8_gram185_left : Option (Grid 12) := box27686_8_gram185_leftRows.map Grid.ofRows
private theorem box27686_8_gram185_left_eq : splitChild? row27686Orientation.signs box27686_8_gram184_left 0 0 1 7 (-64791291125861) false = box27686_8_gram185_left := by decide +kernel

private def box27686_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram184_left 0 0 1 7 (-64791291125861) true).map Grid.toRows)
private def box27686_8_gram185_right : Option (Grid 12) := box27686_8_gram185_rightRows.map Grid.ofRows
private theorem box27686_8_gram185_right_eq : splitChild? row27686Orientation.signs box27686_8_gram184_left 0 0 1 7 (-64791291125861) true = box27686_8_gram185_right := by decide +kernel

private theorem box27686_8_gram186_run : box27686_8_gram185_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram185_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram185_left

private def box27686_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram185_left 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram186_left : Option (Grid 12) := box27686_8_gram186_leftRows.map Grid.ofRows
private theorem box27686_8_gram186_left_eq : splitChild? row27686Orientation.signs box27686_8_gram185_left 0 0 1 10 (64791291125860) false = box27686_8_gram186_left := by decide +kernel

private def box27686_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram185_left 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram186_right : Option (Grid 12) := box27686_8_gram186_rightRows.map Grid.ofRows
private theorem box27686_8_gram186_right_eq : splitChild? row27686Orientation.signs box27686_8_gram185_left 0 0 1 10 (64791291125860) true = box27686_8_gram186_right := by decide +kernel

private def box27686_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram186_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_8_gram187_run0 : Option (Grid 12) := box27686_8_gram187_run0Rows.map Grid.ofRows
private theorem box27686_8_gram187_run0_eq : (box27686_8_gram186_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_8_gram187_run0 := by decide +kernel

private theorem box27686_8_gram187_run : box27686_8_gram186_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_8_gram187_run0 :=
  box27686_8_gram187_run0_eq

private def box27686_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram187_run0 0 0 3 7 (-59632418892745) false).map Grid.toRows)
private def box27686_8_gram187_left : Option (Grid 12) := box27686_8_gram187_leftRows.map Grid.ofRows
private theorem box27686_8_gram187_left_eq : splitChild? row27686Orientation.signs box27686_8_gram187_run0 0 0 3 7 (-59632418892745) false = box27686_8_gram187_left := by decide +kernel

private def box27686_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram187_run0 0 0 3 7 (-59632418892745) true).map Grid.toRows)
private def box27686_8_gram187_right : Option (Grid 12) := box27686_8_gram187_rightRows.map Grid.ofRows
private theorem box27686_8_gram187_right_eq : splitChild? row27686Orientation.signs box27686_8_gram187_run0 0 0 3 7 (-59632418892745) true = box27686_8_gram187_right := by decide +kernel

private def box27686_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram187_left.bind (run row27686Orientation.signs 29 0x1094917490749783703287a1987197417341327043a7709491748173703287a1a3719731327097838173734143a7703287a1a371873170313270))).map Grid.toRows)
private def box27686_8_gram188_run0 : Option (Grid 12) := box27686_8_gram188_run0Rows.map Grid.ofRows
private theorem box27686_8_gram188_run0_eq : (box27686_8_gram187_left.bind (run row27686Orientation.signs 29 0x1094917490749783703287a1987197417341327043a7709491748173703287a1a3719731327097838173734143a7703287a1a371873170313270)) = box27686_8_gram188_run0 := by decide +kernel

private theorem box27686_8_gram188_run : box27686_8_gram187_left.bind (run row27686Orientation.signs 29 0x1094917490749783703287a1987197417341327043a7709491748173703287a1a3719731327097838173734143a7703287a1a371873170313270) = box27686_8_gram188_run0 :=
  box27686_8_gram188_run0_eq

def box27686_8_gram188 : Tree 12 := .close 29 0x1094917490749783703287a1987197417341327043a7709491748173703287a1a3719731327097838173734143a7703287a1a371873170313270
private theorem box27686_8_gram188_checked : box27686_8_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram188_run (by decide +kernel)

private def box27686_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram187_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_8_gram189_run0 : Option (Grid 12) := box27686_8_gram189_run0Rows.map Grid.ofRows
private theorem box27686_8_gram189_run0_eq : (box27686_8_gram187_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_8_gram189_run0 := by decide +kernel

private theorem box27686_8_gram189_run : box27686_8_gram187_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_8_gram189_run0 :=
  box27686_8_gram189_run0_eq

private def box27686_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram189_run0 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram189_left : Option (Grid 12) := box27686_8_gram189_leftRows.map Grid.ofRows
private theorem box27686_8_gram189_left_eq : splitChild? row27686Orientation.signs box27686_8_gram189_run0 0 0 1 7 (-88234466724836) false = box27686_8_gram189_left := by decide +kernel

private def box27686_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram189_run0 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram189_right : Option (Grid 12) := box27686_8_gram189_rightRows.map Grid.ofRows
private theorem box27686_8_gram189_right_eq : splitChild? row27686Orientation.signs box27686_8_gram189_run0 0 0 1 7 (-88234466724836) true = box27686_8_gram189_right := by decide +kernel

private def box27686_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_8_gram190_run0 : Option (Grid 12) := box27686_8_gram190_run0Rows.map Grid.ofRows
private theorem box27686_8_gram190_run0_eq : (box27686_8_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_8_gram190_run0 := by decide +kernel

private theorem box27686_8_gram190_run : box27686_8_gram189_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_8_gram190_run0 :=
  box27686_8_gram190_run0_eq

def box27686_8_gram190 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_8_gram190_checked : box27686_8_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram190_run (by decide +kernel)

private def box27686_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram189_right.bind (run row27686Orientation.signs 20 0x10949174907497839873703287a1974173419831321043a7a38791748173217387a1a471a3719731))).map Grid.toRows)
private def box27686_8_gram191_run0 : Option (Grid 12) := box27686_8_gram191_run0Rows.map Grid.ofRows
private theorem box27686_8_gram191_run0_eq : (box27686_8_gram189_right.bind (run row27686Orientation.signs 20 0x10949174907497839873703287a1974173419831321043a7a38791748173217387a1a471a3719731)) = box27686_8_gram191_run0 := by decide +kernel

private theorem box27686_8_gram191_run : box27686_8_gram189_right.bind (run row27686Orientation.signs 20 0x10949174907497839873703287a1974173419831321043a7a38791748173217387a1a471a3719731) = box27686_8_gram191_run0 :=
  box27686_8_gram191_run0_eq

def box27686_8_gram191 : Tree 12 := .close 20 0x10949174907497839873703287a1974173419831321043a7a38791748173217387a1a471a3719731
private theorem box27686_8_gram191_checked : box27686_8_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram191_run (by decide +kernel)

def box27686_8_gram189 : Tree 12 := .split 2 0x32707031 1 7 (-88234466724836) box27686_8_gram190 box27686_8_gram191
private theorem box27686_8_gram189_checked : box27686_8_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram187_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram189_run box27686_8_gram189_left_eq box27686_8_gram189_right_eq box27686_8_gram190_checked box27686_8_gram191_checked

def box27686_8_gram187 : Tree 12 := .split 1 0xa471 3 7 (-59632418892745) box27686_8_gram188 box27686_8_gram189
private theorem box27686_8_gram187_checked : box27686_8_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram187_run box27686_8_gram187_left_eq box27686_8_gram187_right_eq box27686_8_gram188_checked box27686_8_gram189_checked

private def box27686_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram186_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram192_run0 : Option (Grid 12) := box27686_8_gram192_run0Rows.map Grid.ofRows
private theorem box27686_8_gram192_run0_eq : (box27686_8_gram186_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram192_run0 := by decide +kernel

private theorem box27686_8_gram192_run : box27686_8_gram186_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram192_run0 :=
  box27686_8_gram192_run0_eq

private def box27686_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_run0 0 0 3 7 (-59632418892745) false).map Grid.toRows)
private def box27686_8_gram192_left : Option (Grid 12) := box27686_8_gram192_leftRows.map Grid.ofRows
private theorem box27686_8_gram192_left_eq : splitChild? row27686Orientation.signs box27686_8_gram192_run0 0 0 3 7 (-59632418892745) false = box27686_8_gram192_left := by decide +kernel

private def box27686_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_run0 0 0 3 7 (-59632418892745) true).map Grid.toRows)
private def box27686_8_gram192_right : Option (Grid 12) := box27686_8_gram192_rightRows.map Grid.ofRows
private theorem box27686_8_gram192_right_eq : splitChild? row27686Orientation.signs box27686_8_gram192_run0 0 0 3 7 (-59632418892745) true = box27686_8_gram192_right := by decide +kernel

private theorem box27686_8_gram193_run : box27686_8_gram192_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram192_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram192_left

private def box27686_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram193_left : Option (Grid 12) := box27686_8_gram193_leftRows.map Grid.ofRows
private theorem box27686_8_gram193_left_eq : splitChild? row27686Orientation.signs box27686_8_gram192_left 0 0 1 7 (-88234466724836) false = box27686_8_gram193_left := by decide +kernel

private def box27686_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram193_right : Option (Grid 12) := box27686_8_gram193_rightRows.map Grid.ofRows
private theorem box27686_8_gram193_right_eq : splitChild? row27686Orientation.signs box27686_8_gram192_left 0 0 1 7 (-88234466724836) true = box27686_8_gram193_right := by decide +kernel

private def box27686_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram193_left.bind (run row27686Orientation.signs 4 0x7543547153714371))).map Grid.toRows)
private def box27686_8_gram194_run0 : Option (Grid 12) := box27686_8_gram194_run0Rows.map Grid.ofRows
private theorem box27686_8_gram194_run0_eq : (box27686_8_gram193_left.bind (run row27686Orientation.signs 4 0x7543547153714371)) = box27686_8_gram194_run0 := by decide +kernel

private theorem box27686_8_gram194_run : box27686_8_gram193_left.bind (run row27686Orientation.signs 4 0x7543547153714371) = box27686_8_gram194_run0 :=
  box27686_8_gram194_run0_eq

def box27686_8_gram194 : Tree 12 := .close 4 0x7543547153714371
private theorem box27686_8_gram194_checked : box27686_8_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram194_run (by decide +kernel)

private def box27686_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_8_gram195_run0 : Option (Grid 12) := box27686_8_gram195_run0Rows.map Grid.ofRows
private theorem box27686_8_gram195_run0_eq : (box27686_8_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_8_gram195_run0 := by decide +kernel

private theorem box27686_8_gram195_run : box27686_8_gram193_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_8_gram195_run0 :=
  box27686_8_gram195_run0_eq

def box27686_8_gram195 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_8_gram195_checked : box27686_8_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram195_run (by decide +kernel)

def box27686_8_gram193 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram194 box27686_8_gram195
private theorem box27686_8_gram193_checked : box27686_8_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram193_run box27686_8_gram193_left_eq box27686_8_gram193_right_eq box27686_8_gram194_checked box27686_8_gram195_checked

private theorem box27686_8_gram196_run : box27686_8_gram192_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram192_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram192_right

private def box27686_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram196_left : Option (Grid 12) := box27686_8_gram196_leftRows.map Grid.ofRows
private theorem box27686_8_gram196_left_eq : splitChild? row27686Orientation.signs box27686_8_gram192_right 0 0 1 7 (-88234466724836) false = box27686_8_gram196_left := by decide +kernel

private def box27686_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram192_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram196_right : Option (Grid 12) := box27686_8_gram196_rightRows.map Grid.ofRows
private theorem box27686_8_gram196_right_eq : splitChild? row27686Orientation.signs box27686_8_gram192_right 0 0 1 7 (-88234466724836) true = box27686_8_gram196_right := by decide +kernel

private def box27686_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471))).map Grid.toRows)
private def box27686_8_gram197_run0 : Option (Grid 12) := box27686_8_gram197_run0Rows.map Grid.ofRows
private theorem box27686_8_gram197_run0_eq : (box27686_8_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471)) = box27686_8_gram197_run0 := by decide +kernel

private theorem box27686_8_gram197_run : box27686_8_gram196_left.bind (run row27686Orientation.signs 4 0x7143437143755471) = box27686_8_gram197_run0 :=
  box27686_8_gram197_run0_eq

def box27686_8_gram197 : Tree 12 := .close 4 0x7143437143755471
private theorem box27686_8_gram197_checked : box27686_8_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram197_run (by decide +kernel)

private def box27686_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_8_gram198_run0 : Option (Grid 12) := box27686_8_gram198_run0Rows.map Grid.ofRows
private theorem box27686_8_gram198_run0_eq : (box27686_8_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_8_gram198_run0 := by decide +kernel

private theorem box27686_8_gram198_run : box27686_8_gram196_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_8_gram198_run0 :=
  box27686_8_gram198_run0_eq

def box27686_8_gram198 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_8_gram198_checked : box27686_8_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram198_run (by decide +kernel)

def box27686_8_gram196 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram197 box27686_8_gram198
private theorem box27686_8_gram196_checked : box27686_8_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram196_run box27686_8_gram196_left_eq box27686_8_gram196_right_eq box27686_8_gram197_checked box27686_8_gram198_checked

def box27686_8_gram192 : Tree 12 := .split 1 0x75a1 3 7 (-59632418892745) box27686_8_gram193 box27686_8_gram196
private theorem box27686_8_gram192_checked : box27686_8_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram192_run box27686_8_gram192_left_eq box27686_8_gram192_right_eq box27686_8_gram193_checked box27686_8_gram196_checked

def box27686_8_gram186 : Tree 12 := .split 0 0x0 1 10 (64791291125860) box27686_8_gram187 box27686_8_gram192
private theorem box27686_8_gram186_checked : box27686_8_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram186_run box27686_8_gram186_left_eq box27686_8_gram186_right_eq box27686_8_gram187_checked box27686_8_gram192_checked

private def box27686_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram185_right.bind (run row27686Orientation.signs 32 0x21733270213073207032703132707320703270313270732070327031327073207032703173207031732070317320703173207031732070317320703173207031))).map Grid.toRows)
private def box27686_8_gram199_run0 : Option (Grid 12) := box27686_8_gram199_run0Rows.map Grid.ofRows
private theorem box27686_8_gram199_run0_eq : (box27686_8_gram185_right.bind (run row27686Orientation.signs 32 0x21733270213073207032703132707320703270313270732070327031327073207032703173207031732070317320703173207031732070317320703173207031)) = box27686_8_gram199_run0 := by decide +kernel

private theorem box27686_8_gram199_run : box27686_8_gram185_right.bind (run row27686Orientation.signs 32 0x21733270213073207032703132707320703270313270732070327031327073207032703173207031732070317320703173207031732070317320703173207031) = box27686_8_gram199_run0 :=
  box27686_8_gram199_run0_eq

private def box27686_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram199_run0 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram199_left : Option (Grid 12) := box27686_8_gram199_leftRows.map Grid.ofRows
private theorem box27686_8_gram199_left_eq : splitChild? row27686Orientation.signs box27686_8_gram199_run0 0 0 1 10 (64791291125860) false = box27686_8_gram199_left := by decide +kernel

private def box27686_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram199_run0 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram199_right : Option (Grid 12) := box27686_8_gram199_rightRows.map Grid.ofRows
private theorem box27686_8_gram199_right_eq : splitChild? row27686Orientation.signs box27686_8_gram199_run0 0 0 1 10 (64791291125860) true = box27686_8_gram199_right := by decide +kernel

private def box27686_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram199_left.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210))).map Grid.toRows)
private def box27686_8_gram200_run0 : Option (Grid 12) := box27686_8_gram200_run0Rows.map Grid.ofRows
private theorem box27686_8_gram200_run0_eq : (box27686_8_gram199_left.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210)) = box27686_8_gram200_run0 := by decide +kernel

private theorem box27686_8_gram200_run : box27686_8_gram199_left.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210) = box27686_8_gram200_run0 :=
  box27686_8_gram200_run0_eq

def box27686_8_gram200 : Tree 12 := .close 7 0x2170213021737032327121303210
private theorem box27686_8_gram200_checked : box27686_8_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram200_run (by decide +kernel)

private def box27686_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram199_right.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210))).map Grid.toRows)
private def box27686_8_gram201_run0 : Option (Grid 12) := box27686_8_gram201_run0Rows.map Grid.ofRows
private theorem box27686_8_gram201_run0_eq : (box27686_8_gram199_right.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210)) = box27686_8_gram201_run0 := by decide +kernel

private theorem box27686_8_gram201_run : box27686_8_gram199_right.bind (run row27686Orientation.signs 7 0x2170213021737032327121303210) = box27686_8_gram201_run0 :=
  box27686_8_gram201_run0_eq

def box27686_8_gram201 : Tree 12 := .close 7 0x2170213021737032327121303210
private theorem box27686_8_gram201_checked : box27686_8_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram201_run (by decide +kernel)

def box27686_8_gram199 : Tree 12 := .split 32 0x21733270213073207032703132707320703270313270732070327031327073207032703173207031732070317320703173207031732070317320703173207031 1 10 (64791291125860) box27686_8_gram200 box27686_8_gram201
private theorem box27686_8_gram199_checked : box27686_8_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram199_run box27686_8_gram199_left_eq box27686_8_gram199_right_eq box27686_8_gram200_checked box27686_8_gram201_checked

def box27686_8_gram185 : Tree 12 := .split 0 0x0 1 7 (-64791291125861) box27686_8_gram186 box27686_8_gram199
theorem box27686_8_gram185_checked : box27686_8_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram185_run box27686_8_gram185_left_eq box27686_8_gram185_right_eq box27686_8_gram186_checked box27686_8_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
