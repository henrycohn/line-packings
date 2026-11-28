module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram182_run : box27686_7_gram181_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram181_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram181_left

private def box27686_7_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram181_left 0 0 3 7 (-35992111396689) false).map Grid.toRows)
private def box27686_7_gram182_left : Option (Grid 12) := box27686_7_gram182_leftRows.map Grid.ofRows
private theorem box27686_7_gram182_left_eq : splitChild? row27686Orientation.signs box27686_7_gram181_left 0 0 3 7 (-35992111396689) false = box27686_7_gram182_left := by decide +kernel

private def box27686_7_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram181_left 0 0 3 7 (-35992111396689) true).map Grid.toRows)
private def box27686_7_gram182_right : Option (Grid 12) := box27686_7_gram182_rightRows.map Grid.ofRows
private theorem box27686_7_gram182_right_eq : splitChild? row27686Orientation.signs box27686_7_gram181_left 0 0 3 7 (-35992111396689) true = box27686_7_gram182_right := by decide +kernel

private theorem box27686_7_gram183_run : box27686_7_gram182_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram182_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram182_left

private def box27686_7_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram182_left 0 0 1 7 (-64341176766532) false).map Grid.toRows)
private def box27686_7_gram183_left : Option (Grid 12) := box27686_7_gram183_leftRows.map Grid.ofRows
private theorem box27686_7_gram183_left_eq : splitChild? row27686Orientation.signs box27686_7_gram182_left 0 0 1 7 (-64341176766532) false = box27686_7_gram183_left := by decide +kernel

private def box27686_7_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram182_left 0 0 1 7 (-64341176766532) true).map Grid.toRows)
private def box27686_7_gram183_right : Option (Grid 12) := box27686_7_gram183_rightRows.map Grid.ofRows
private theorem box27686_7_gram183_right_eq : splitChild? row27686Orientation.signs box27686_7_gram182_left 0 0 1 7 (-64341176766532) true = box27686_7_gram183_right := by decide +kernel

private theorem box27686_7_gram184_run : box27686_7_gram183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram183_left

private def box27686_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram183_left 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram184_left : Option (Grid 12) := box27686_7_gram184_leftRows.map Grid.ofRows
private theorem box27686_7_gram184_left_eq : splitChild? row27686Orientation.signs box27686_7_gram183_left 0 0 1 10 (64341176766531) false = box27686_7_gram184_left := by decide +kernel

private def box27686_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram183_left 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram184_right : Option (Grid 12) := box27686_7_gram184_rightRows.map Grid.ofRows
private theorem box27686_7_gram184_right_eq : splitChild? row27686Orientation.signs box27686_7_gram183_left 0 0 1 10 (64341176766531) true = box27686_7_gram184_right := by decide +kernel

private def box27686_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram184_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_7_gram185_run0 : Option (Grid 12) := box27686_7_gram185_run0Rows.map Grid.ofRows
private theorem box27686_7_gram185_run0_eq : (box27686_7_gram184_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_7_gram185_run0 := by decide +kernel

private theorem box27686_7_gram185_run : box27686_7_gram184_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_7_gram185_run0 :=
  box27686_7_gram185_run0_eq

private def box27686_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram185_run0 0 0 3 7 (-60117885212983) false).map Grid.toRows)
private def box27686_7_gram185_left : Option (Grid 12) := box27686_7_gram185_leftRows.map Grid.ofRows
private theorem box27686_7_gram185_left_eq : splitChild? row27686Orientation.signs box27686_7_gram185_run0 0 0 3 7 (-60117885212983) false = box27686_7_gram185_left := by decide +kernel

private def box27686_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram185_run0 0 0 3 7 (-60117885212983) true).map Grid.toRows)
private def box27686_7_gram185_right : Option (Grid 12) := box27686_7_gram185_rightRows.map Grid.ofRows
private theorem box27686_7_gram185_right_eq : splitChild? row27686Orientation.signs box27686_7_gram185_run0 0 0 3 7 (-60117885212983) true = box27686_7_gram185_right := by decide +kernel

private def box27686_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram185_left.bind (run row27686Orientation.signs 19 0x90749783908398738073703298719741327070949174973170327341327043a787a1a3718731))).map Grid.toRows)
private def box27686_7_gram186_run0 : Option (Grid 12) := box27686_7_gram186_run0Rows.map Grid.ofRows
private theorem box27686_7_gram186_run0_eq : (box27686_7_gram185_left.bind (run row27686Orientation.signs 19 0x90749783908398738073703298719741327070949174973170327341327043a787a1a3718731)) = box27686_7_gram186_run0 := by decide +kernel

private theorem box27686_7_gram186_run : box27686_7_gram185_left.bind (run row27686Orientation.signs 19 0x90749783908398738073703298719741327070949174973170327341327043a787a1a3718731) = box27686_7_gram186_run0 :=
  box27686_7_gram186_run0_eq

def box27686_7_gram186 : Tree 12 := .close 19 0x90749783908398738073703298719741327070949174973170327341327043a787a1a3718731
private theorem box27686_7_gram186_checked : box27686_7_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram185_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram186_run (by decide +kernel)

private def box27686_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram185_right.bind (run row27686Orientation.signs 8 0x21304391327091747032973170313270))).map Grid.toRows)
private def box27686_7_gram187_run0 : Option (Grid 12) := box27686_7_gram187_run0Rows.map Grid.ofRows
private theorem box27686_7_gram187_run0_eq : (box27686_7_gram185_right.bind (run row27686Orientation.signs 8 0x21304391327091747032973170313270)) = box27686_7_gram187_run0 := by decide +kernel

private theorem box27686_7_gram187_run : box27686_7_gram185_right.bind (run row27686Orientation.signs 8 0x21304391327091747032973170313270) = box27686_7_gram187_run0 :=
  box27686_7_gram187_run0_eq

private def box27686_7_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram187_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram187_left : Option (Grid 12) := box27686_7_gram187_leftRows.map Grid.ofRows
private theorem box27686_7_gram187_left_eq : splitChild? row27686Orientation.signs box27686_7_gram187_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram187_left := by decide +kernel

private def box27686_7_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram187_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram187_right : Option (Grid 12) := box27686_7_gram187_rightRows.map Grid.ofRows
private theorem box27686_7_gram187_right_eq : splitChild? row27686Orientation.signs box27686_7_gram187_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram187_right := by decide +kernel

private def box27686_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram187_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_7_gram188_run0 : Option (Grid 12) := box27686_7_gram188_run0Rows.map Grid.ofRows
private theorem box27686_7_gram188_run0_eq : (box27686_7_gram187_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_7_gram188_run0 := by decide +kernel

private theorem box27686_7_gram188_run : box27686_7_gram187_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_7_gram188_run0 :=
  box27686_7_gram188_run0_eq

def box27686_7_gram188 : Tree 12 := .close 3 0x714343717341
private theorem box27686_7_gram188_checked : box27686_7_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram188_run (by decide +kernel)

private def box27686_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram187_right.bind (run row27686Orientation.signs 27 0x90749783908398738073703287a1408198718471974173417031321084a743a7a387917481732173807387a1a471a371734197317031))).map Grid.toRows)
private def box27686_7_gram189_run0 : Option (Grid 12) := box27686_7_gram189_run0Rows.map Grid.ofRows
private theorem box27686_7_gram189_run0_eq : (box27686_7_gram187_right.bind (run row27686Orientation.signs 27 0x90749783908398738073703287a1408198718471974173417031321084a743a7a387917481732173807387a1a471a371734197317031)) = box27686_7_gram189_run0 := by decide +kernel

private theorem box27686_7_gram189_run : box27686_7_gram187_right.bind (run row27686Orientation.signs 27 0x90749783908398738073703287a1408198718471974173417031321084a743a7a387917481732173807387a1a471a371734197317031) = box27686_7_gram189_run0 :=
  box27686_7_gram189_run0_eq

def box27686_7_gram189 : Tree 12 := .close 27 0x90749783908398738073703287a1408198718471974173417031321084a743a7a387917481732173807387a1a471a371734197317031
private theorem box27686_7_gram189_checked : box27686_7_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram189_run (by decide +kernel)

def box27686_7_gram187 : Tree 12 := .split 8 0x21304391327091747032973170313270 1 7 (-87828585099818) box27686_7_gram188 box27686_7_gram189
private theorem box27686_7_gram187_checked : box27686_7_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram187_run box27686_7_gram187_left_eq box27686_7_gram187_right_eq box27686_7_gram188_checked box27686_7_gram189_checked

def box27686_7_gram185 : Tree 12 := .split 1 0xa471 3 7 (-60117885212983) box27686_7_gram186 box27686_7_gram187
private theorem box27686_7_gram185_checked : box27686_7_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram185_run box27686_7_gram185_left_eq box27686_7_gram185_right_eq box27686_7_gram186_checked box27686_7_gram187_checked

private def box27686_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram184_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram190_run0 : Option (Grid 12) := box27686_7_gram190_run0Rows.map Grid.ofRows
private theorem box27686_7_gram190_run0_eq : (box27686_7_gram184_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram190_run0 := by decide +kernel

private theorem box27686_7_gram190_run : box27686_7_gram184_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram190_run0 :=
  box27686_7_gram190_run0_eq

private def box27686_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram190_run0 0 0 3 7 (-60117885212983) false).map Grid.toRows)
private def box27686_7_gram190_left : Option (Grid 12) := box27686_7_gram190_leftRows.map Grid.ofRows
private theorem box27686_7_gram190_left_eq : splitChild? row27686Orientation.signs box27686_7_gram190_run0 0 0 3 7 (-60117885212983) false = box27686_7_gram190_left := by decide +kernel

private def box27686_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram190_run0 0 0 3 7 (-60117885212983) true).map Grid.toRows)
private def box27686_7_gram190_right : Option (Grid 12) := box27686_7_gram190_rightRows.map Grid.ofRows
private theorem box27686_7_gram190_right_eq : splitChild? row27686Orientation.signs box27686_7_gram190_run0 0 0 3 7 (-60117885212983) true = box27686_7_gram190_right := by decide +kernel

private theorem box27686_7_gram191_run : box27686_7_gram190_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram190_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram190_left

private def box27686_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram190_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram191_left : Option (Grid 12) := box27686_7_gram191_leftRows.map Grid.ofRows
private theorem box27686_7_gram191_left_eq : splitChild? row27686Orientation.signs box27686_7_gram190_left 0 0 1 7 (-87828585099818) false = box27686_7_gram191_left := by decide +kernel

private def box27686_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram190_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram191_right : Option (Grid 12) := box27686_7_gram191_rightRows.map Grid.ofRows
private theorem box27686_7_gram191_right_eq : splitChild? row27686Orientation.signs box27686_7_gram190_left 0 0 1 7 (-87828585099818) true = box27686_7_gram191_right := by decide +kernel

private def box27686_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram191_left.bind (run row27686Orientation.signs 4 0x7543547153714371))).map Grid.toRows)
private def box27686_7_gram192_run0 : Option (Grid 12) := box27686_7_gram192_run0Rows.map Grid.ofRows
private theorem box27686_7_gram192_run0_eq : (box27686_7_gram191_left.bind (run row27686Orientation.signs 4 0x7543547153714371)) = box27686_7_gram192_run0 := by decide +kernel

private theorem box27686_7_gram192_run : box27686_7_gram191_left.bind (run row27686Orientation.signs 4 0x7543547153714371) = box27686_7_gram192_run0 :=
  box27686_7_gram192_run0_eq

def box27686_7_gram192 : Tree 12 := .close 4 0x7543547153714371
private theorem box27686_7_gram192_checked : box27686_7_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram192_run (by decide +kernel)

private def box27686_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram191_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341))).map Grid.toRows)
private def box27686_7_gram193_run0 : Option (Grid 12) := box27686_7_gram193_run0Rows.map Grid.ofRows
private theorem box27686_7_gram193_run0_eq : (box27686_7_gram191_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341)) = box27686_7_gram193_run0 := by decide +kernel

private theorem box27686_7_gram193_run : box27686_7_gram191_right.bind (run row27686Orientation.signs 6 0x754375a154a1a47143717341) = box27686_7_gram193_run0 :=
  box27686_7_gram193_run0_eq

def box27686_7_gram193 : Tree 12 := .close 6 0x754375a154a1a47143717341
private theorem box27686_7_gram193_checked : box27686_7_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram193_run (by decide +kernel)

def box27686_7_gram191 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram192 box27686_7_gram193
private theorem box27686_7_gram191_checked : box27686_7_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram191_run box27686_7_gram191_left_eq box27686_7_gram191_right_eq box27686_7_gram192_checked box27686_7_gram193_checked

private def box27686_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram190_right.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_7_gram194_run0 : Option (Grid 12) := box27686_7_gram194_run0Rows.map Grid.ofRows
private theorem box27686_7_gram194_run0_eq : (box27686_7_gram190_right.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_7_gram194_run0 := by decide +kernel

private theorem box27686_7_gram194_run : box27686_7_gram190_right.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_7_gram194_run0 :=
  box27686_7_gram194_run0_eq

private def box27686_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram194_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram194_left : Option (Grid 12) := box27686_7_gram194_leftRows.map Grid.ofRows
private theorem box27686_7_gram194_left_eq : splitChild? row27686Orientation.signs box27686_7_gram194_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram194_left := by decide +kernel

private def box27686_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram194_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram194_right : Option (Grid 12) := box27686_7_gram194_rightRows.map Grid.ofRows
private theorem box27686_7_gram194_right_eq : splitChild? row27686Orientation.signs box27686_7_gram194_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram194_right := by decide +kernel

private def box27686_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram194_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_7_gram195_run0 : Option (Grid 12) := box27686_7_gram195_run0Rows.map Grid.ofRows
private theorem box27686_7_gram195_run0_eq : (box27686_7_gram194_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_7_gram195_run0 := by decide +kernel

private theorem box27686_7_gram195_run : box27686_7_gram194_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_7_gram195_run0 :=
  box27686_7_gram195_run0_eq

def box27686_7_gram195 : Tree 12 := .close 3 0x714343717341
private theorem box27686_7_gram195_checked : box27686_7_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram194_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram195_run (by decide +kernel)

private def box27686_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram194_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_7_gram196_run0 : Option (Grid 12) := box27686_7_gram196_run0Rows.map Grid.ofRows
private theorem box27686_7_gram196_run0_eq : (box27686_7_gram194_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_7_gram196_run0 := by decide +kernel

private theorem box27686_7_gram196_run : box27686_7_gram194_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_7_gram196_run0 :=
  box27686_7_gram196_run0_eq

def box27686_7_gram196 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_7_gram196_checked : box27686_7_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram196_run (by decide +kernel)

def box27686_7_gram194 : Tree 12 := .split 3 0x439191749731 1 7 (-87828585099818) box27686_7_gram195 box27686_7_gram196
private theorem box27686_7_gram194_checked : box27686_7_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram190_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram194_run box27686_7_gram194_left_eq box27686_7_gram194_right_eq box27686_7_gram195_checked box27686_7_gram196_checked

def box27686_7_gram190 : Tree 12 := .split 1 0x75a1 3 7 (-60117885212983) box27686_7_gram191 box27686_7_gram194
private theorem box27686_7_gram190_checked : box27686_7_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram190_run box27686_7_gram190_left_eq box27686_7_gram190_right_eq box27686_7_gram191_checked box27686_7_gram194_checked

def box27686_7_gram184 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram185 box27686_7_gram190
private theorem box27686_7_gram184_checked : box27686_7_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram184_run box27686_7_gram184_left_eq box27686_7_gram184_right_eq box27686_7_gram185_checked box27686_7_gram190_checked

private def box27686_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram183_right.bind (run row27686Orientation.signs 29 0x31202173327121307320321021737031327021307320703270313270732070327031327073207032703173207031732070317320703173207031))).map Grid.toRows)
private def box27686_7_gram197_run0 : Option (Grid 12) := box27686_7_gram197_run0Rows.map Grid.ofRows
private theorem box27686_7_gram197_run0_eq : (box27686_7_gram183_right.bind (run row27686Orientation.signs 29 0x31202173327121307320321021737031327021307320703270313270732070327031327073207032703173207031732070317320703173207031)) = box27686_7_gram197_run0 := by decide +kernel

private theorem box27686_7_gram197_run : box27686_7_gram183_right.bind (run row27686Orientation.signs 29 0x31202173327121307320321021737031327021307320703270313270732070327031327073207032703173207031732070317320703173207031) = box27686_7_gram197_run0 :=
  box27686_7_gram197_run0_eq

def box27686_7_gram197 : Tree 12 := .close 29 0x31202173327121307320321021737031327021307320703270313270732070327031327073207032703173207031732070317320703173207031
private theorem box27686_7_gram197_checked : box27686_7_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram197_run (by decide +kernel)

def box27686_7_gram183 : Tree 12 := .split 0 0x0 1 7 (-64341176766532) box27686_7_gram184 box27686_7_gram197
private theorem box27686_7_gram183_checked : box27686_7_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram183_run box27686_7_gram183_left_eq box27686_7_gram183_right_eq box27686_7_gram184_checked box27686_7_gram197_checked

private def box27686_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram182_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_7_gram198_run0 : Option (Grid 12) := box27686_7_gram198_run0Rows.map Grid.ofRows
private theorem box27686_7_gram198_run0_eq : (box27686_7_gram182_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_7_gram198_run0 := by decide +kernel

private theorem box27686_7_gram198_run : box27686_7_gram182_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_7_gram198_run0 :=
  box27686_7_gram198_run0_eq

private def box27686_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram198_run0 0 0 1 7 (-64341176766532) false).map Grid.toRows)
private def box27686_7_gram198_left : Option (Grid 12) := box27686_7_gram198_leftRows.map Grid.ofRows
private theorem box27686_7_gram198_left_eq : splitChild? row27686Orientation.signs box27686_7_gram198_run0 0 0 1 7 (-64341176766532) false = box27686_7_gram198_left := by decide +kernel

private def box27686_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram198_run0 0 0 1 7 (-64341176766532) true).map Grid.toRows)
private def box27686_7_gram198_right : Option (Grid 12) := box27686_7_gram198_rightRows.map Grid.ofRows
private theorem box27686_7_gram198_right_eq : splitChild? row27686Orientation.signs box27686_7_gram198_run0 0 0 1 7 (-64341176766532) true = box27686_7_gram198_right := by decide +kernel

private theorem box27686_7_gram199_run : box27686_7_gram198_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram198_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram198_left

private def box27686_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram198_left 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram199_left : Option (Grid 12) := box27686_7_gram199_leftRows.map Grid.ofRows
private theorem box27686_7_gram199_left_eq : splitChild? row27686Orientation.signs box27686_7_gram198_left 0 0 1 10 (64341176766531) false = box27686_7_gram199_left := by decide +kernel

private def box27686_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram198_left 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram199_right : Option (Grid 12) := box27686_7_gram199_rightRows.map Grid.ofRows
private theorem box27686_7_gram199_right_eq : splitChild? row27686Orientation.signs box27686_7_gram198_left 0 0 1 10 (64341176766531) true = box27686_7_gram199_right := by decide +kernel

private theorem box27686_7_gram200_run : box27686_7_gram199_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram199_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram199_left

private def box27686_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram199_left 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram200_left : Option (Grid 12) := box27686_7_gram200_leftRows.map Grid.ofRows
private theorem box27686_7_gram200_left_eq : splitChild? row27686Orientation.signs box27686_7_gram199_left 0 0 3 7 (-11866337580396) false = box27686_7_gram200_left := by decide +kernel

private def box27686_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram199_left 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram200_right : Option (Grid 12) := box27686_7_gram200_rightRows.map Grid.ofRows
private theorem box27686_7_gram200_right_eq : splitChild? row27686Orientation.signs box27686_7_gram199_left 0 0 3 7 (-11866337580396) true = box27686_7_gram200_right := by decide +kernel

private theorem box27686_7_gram201_run : box27686_7_gram200_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram200_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram200_left

private def box27686_7_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram200_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram201_left : Option (Grid 12) := box27686_7_gram201_leftRows.map Grid.ofRows
private theorem box27686_7_gram201_left_eq : splitChild? row27686Orientation.signs box27686_7_gram200_left 0 0 1 7 (-87828585099818) false = box27686_7_gram201_left := by decide +kernel

private def box27686_7_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram200_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram201_right : Option (Grid 12) := box27686_7_gram201_rightRows.map Grid.ofRows
private theorem box27686_7_gram201_right_eq : splitChild? row27686Orientation.signs box27686_7_gram200_left 0 0 1 7 (-87828585099818) true = box27686_7_gram201_right := by decide +kernel

private def box27686_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram201_left.bind (run row27686Orientation.signs 4 0x9741917497317031))).map Grid.toRows)
private def box27686_7_gram202_run0 : Option (Grid 12) := box27686_7_gram202_run0Rows.map Grid.ofRows
private theorem box27686_7_gram202_run0_eq : (box27686_7_gram201_left.bind (run row27686Orientation.signs 4 0x9741917497317031)) = box27686_7_gram202_run0 := by decide +kernel

private theorem box27686_7_gram202_run : box27686_7_gram201_left.bind (run row27686Orientation.signs 4 0x9741917497317031) = box27686_7_gram202_run0 :=
  box27686_7_gram202_run0_eq

private def box27686_7_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram202_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram202_left : Option (Grid 12) := box27686_7_gram202_leftRows.map Grid.ofRows
private theorem box27686_7_gram202_left_eq : splitChild? row27686Orientation.signs box27686_7_gram202_run0 0 0 1 10 (40853768433245) false = box27686_7_gram202_left := by decide +kernel

private def box27686_7_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram202_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram202_right : Option (Grid 12) := box27686_7_gram202_rightRows.map Grid.ofRows
private theorem box27686_7_gram202_right_eq : splitChild? row27686Orientation.signs box27686_7_gram202_run0 0 0 1 10 (40853768433245) true = box27686_7_gram202_right := by decide +kernel

private def box27686_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram202_left.bind (run row27686Orientation.signs 11 0x8174849387a14371987043a78173807387a1a471a371))).map Grid.toRows)
private def box27686_7_gram203_run0 : Option (Grid 12) := box27686_7_gram203_run0Rows.map Grid.ofRows
private theorem box27686_7_gram203_run0_eq : (box27686_7_gram202_left.bind (run row27686Orientation.signs 11 0x8174849387a14371987043a78173807387a1a471a371)) = box27686_7_gram203_run0 := by decide +kernel

private theorem box27686_7_gram203_run : box27686_7_gram202_left.bind (run row27686Orientation.signs 11 0x8174849387a14371987043a78173807387a1a471a371) = box27686_7_gram203_run0 :=
  box27686_7_gram203_run0_eq

def box27686_7_gram203 : Tree 12 := .close 11 0x8174849387a14371987043a78173807387a1a471a371
private theorem box27686_7_gram203_checked : box27686_7_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram203_run (by decide +kernel)

private def box27686_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram202_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram204_run0 : Option (Grid 12) := box27686_7_gram204_run0Rows.map Grid.ofRows
private theorem box27686_7_gram204_run0_eq : (box27686_7_gram202_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_7_gram204_run0 := by decide +kernel

private theorem box27686_7_gram204_run : box27686_7_gram202_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_7_gram204_run0 :=
  box27686_7_gram204_run0_eq

def box27686_7_gram204 : Tree 12 := .close 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_7_gram204_checked : box27686_7_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram204_run (by decide +kernel)

def box27686_7_gram202 : Tree 12 := .split 4 0x9741917497317031 1 10 (40853768433245) box27686_7_gram203 box27686_7_gram204
private theorem box27686_7_gram202_checked : box27686_7_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram201_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram202_run box27686_7_gram202_left_eq box27686_7_gram202_right_eq box27686_7_gram203_checked box27686_7_gram204_checked

private def box27686_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram201_right.bind (run row27686Orientation.signs 17 0x8174849387a14371981091749783807343819871847184a79174817387a1a4719731))).map Grid.toRows)
private def box27686_7_gram205_run0 : Option (Grid 12) := box27686_7_gram205_run0Rows.map Grid.ofRows
private theorem box27686_7_gram205_run0_eq : (box27686_7_gram201_right.bind (run row27686Orientation.signs 17 0x8174849387a14371981091749783807343819871847184a79174817387a1a4719731)) = box27686_7_gram205_run0 := by decide +kernel

private theorem box27686_7_gram205_run : box27686_7_gram201_right.bind (run row27686Orientation.signs 17 0x8174849387a14371981091749783807343819871847184a79174817387a1a4719731) = box27686_7_gram205_run0 :=
  box27686_7_gram205_run0_eq

def box27686_7_gram205 : Tree 12 := .close 17 0x8174849387a14371981091749783807343819871847184a79174817387a1a4719731
private theorem box27686_7_gram205_checked : box27686_7_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram205_run (by decide +kernel)

def box27686_7_gram201 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram202 box27686_7_gram205
private theorem box27686_7_gram201_checked : box27686_7_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram201_run box27686_7_gram201_left_eq box27686_7_gram201_right_eq box27686_7_gram202_checked box27686_7_gram205_checked

private theorem box27686_7_gram206_run : box27686_7_gram200_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram200_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram200_right

private def box27686_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram200_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram206_left : Option (Grid 12) := box27686_7_gram206_leftRows.map Grid.ofRows
private theorem box27686_7_gram206_left_eq : splitChild? row27686Orientation.signs box27686_7_gram200_right 0 0 1 7 (-87828585099818) false = box27686_7_gram206_left := by decide +kernel

private def box27686_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram200_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram206_right : Option (Grid 12) := box27686_7_gram206_rightRows.map Grid.ofRows
private theorem box27686_7_gram206_right_eq : splitChild? row27686Orientation.signs box27686_7_gram200_right 0 0 1 7 (-87828585099818) true = box27686_7_gram206_right := by decide +kernel

private def box27686_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram206_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_7_gram207_run0 : Option (Grid 12) := box27686_7_gram207_run0Rows.map Grid.ofRows
private theorem box27686_7_gram207_run0_eq : (box27686_7_gram206_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_7_gram207_run0 := by decide +kernel

private theorem box27686_7_gram207_run : box27686_7_gram206_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_7_gram207_run0 :=
  box27686_7_gram207_run0_eq

private def box27686_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram207_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram207_left : Option (Grid 12) := box27686_7_gram207_leftRows.map Grid.ofRows
private theorem box27686_7_gram207_left_eq : splitChild? row27686Orientation.signs box27686_7_gram207_run0 0 0 1 10 (40853768433245) false = box27686_7_gram207_left := by decide +kernel

private def box27686_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram207_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram207_right : Option (Grid 12) := box27686_7_gram207_rightRows.map Grid.ofRows
private theorem box27686_7_gram207_right_eq : splitChild? row27686Orientation.signs box27686_7_gram207_run0 0 0 1 10 (40853768433245) true = box27686_7_gram207_right := by decide +kernel

private def box27686_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram207_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram208_run0 : Option (Grid 12) := box27686_7_gram208_run0Rows.map Grid.ofRows
private theorem box27686_7_gram208_run0_eq : (box27686_7_gram207_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_7_gram208_run0 := by decide +kernel

private theorem box27686_7_gram208_run : box27686_7_gram207_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_7_gram208_run0 :=
  box27686_7_gram208_run0_eq

def box27686_7_gram208 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_7_gram208_checked : box27686_7_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram208_run (by decide +kernel)

private def box27686_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram207_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram209_run0 : Option (Grid 12) := box27686_7_gram209_run0Rows.map Grid.ofRows
private theorem box27686_7_gram209_run0_eq : (box27686_7_gram207_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371)) = box27686_7_gram209_run0 := by decide +kernel

private theorem box27686_7_gram209_run : box27686_7_gram207_right.bind (run row27686Orientation.signs 14 0x87418490984084938473807387a14371437587a375a154a1a471a371) = box27686_7_gram209_run0 :=
  box27686_7_gram209_run0_eq

def box27686_7_gram209 : Tree 12 := .close 14 0x87418490984084938473807387a14371437587a375a154a1a471a371
private theorem box27686_7_gram209_checked : box27686_7_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram209_run (by decide +kernel)

def box27686_7_gram207 : Tree 12 := .split 2 0x84717031 1 10 (40853768433245) box27686_7_gram208 box27686_7_gram209
private theorem box27686_7_gram207_checked : box27686_7_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram207_run box27686_7_gram207_left_eq box27686_7_gram207_right_eq box27686_7_gram208_checked box27686_7_gram209_checked

private def box27686_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram206_right.bind (run row27686Orientation.signs 14 0x97319174978387a1974191809840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_7_gram210_run0 : Option (Grid 12) := box27686_7_gram210_run0Rows.map Grid.ofRows
private theorem box27686_7_gram210_run0_eq : (box27686_7_gram206_right.bind (run row27686Orientation.signs 14 0x97319174978387a1974191809840983084a78173807387a1a4718471)) = box27686_7_gram210_run0 := by decide +kernel

private theorem box27686_7_gram210_run : box27686_7_gram206_right.bind (run row27686Orientation.signs 14 0x97319174978387a1974191809840983084a78173807387a1a4718471) = box27686_7_gram210_run0 :=
  box27686_7_gram210_run0_eq

def box27686_7_gram210 : Tree 12 := .close 14 0x97319174978387a1974191809840983084a78173807387a1a4718471
private theorem box27686_7_gram210_checked : box27686_7_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram210_run (by decide +kernel)

def box27686_7_gram206 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram207 box27686_7_gram210
private theorem box27686_7_gram206_checked : box27686_7_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram206_run box27686_7_gram206_left_eq box27686_7_gram206_right_eq box27686_7_gram207_checked box27686_7_gram210_checked

def box27686_7_gram200 : Tree 12 := .split 0 0x0 3 7 (-11866337580396) box27686_7_gram201 box27686_7_gram206
private theorem box27686_7_gram200_checked : box27686_7_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram200_run box27686_7_gram200_left_eq box27686_7_gram200_right_eq box27686_7_gram201_checked box27686_7_gram206_checked

private def box27686_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram199_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram211_run0 : Option (Grid 12) := box27686_7_gram211_run0Rows.map Grid.ofRows
private theorem box27686_7_gram211_run0_eq : (box27686_7_gram199_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram211_run0 := by decide +kernel

private theorem box27686_7_gram211_run : box27686_7_gram199_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram211_run0 :=
  box27686_7_gram211_run0_eq

private def box27686_7_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram211_left : Option (Grid 12) := box27686_7_gram211_leftRows.map Grid.ofRows
private theorem box27686_7_gram211_left_eq : splitChild? row27686Orientation.signs box27686_7_gram211_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram211_left := by decide +kernel

private def box27686_7_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram211_right : Option (Grid 12) := box27686_7_gram211_rightRows.map Grid.ofRows
private theorem box27686_7_gram211_right_eq : splitChild? row27686Orientation.signs box27686_7_gram211_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram211_right := by decide +kernel

private theorem box27686_7_gram212_run : box27686_7_gram211_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram211_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram211_left

private def box27686_7_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram212_left : Option (Grid 12) := box27686_7_gram212_leftRows.map Grid.ofRows
private theorem box27686_7_gram212_left_eq : splitChild? row27686Orientation.signs box27686_7_gram211_left 0 0 1 7 (-87828585099818) false = box27686_7_gram212_left := by decide +kernel

private def box27686_7_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram212_right : Option (Grid 12) := box27686_7_gram212_rightRows.map Grid.ofRows
private theorem box27686_7_gram212_right_eq : splitChild? row27686Orientation.signs box27686_7_gram211_left 0 0 1 7 (-87828585099818) true = box27686_7_gram212_right := by decide +kernel

private def box27686_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram212_left.bind (run row27686Orientation.signs 17 0x8493983191739740914087a397417341403191434371a9414375a4715471a3717031))).map Grid.toRows)
private def box27686_7_gram213_run0 : Option (Grid 12) := box27686_7_gram213_run0Rows.map Grid.ofRows
private theorem box27686_7_gram213_run0_eq : (box27686_7_gram212_left.bind (run row27686Orientation.signs 17 0x8493983191739740914087a397417341403191434371a9414375a4715471a3717031)) = box27686_7_gram213_run0 := by decide +kernel

private theorem box27686_7_gram213_run : box27686_7_gram212_left.bind (run row27686Orientation.signs 17 0x8493983191739740914087a397417341403191434371a9414375a4715471a3717031) = box27686_7_gram213_run0 :=
  box27686_7_gram213_run0_eq

private def box27686_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram213_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram213_left : Option (Grid 12) := box27686_7_gram213_leftRows.map Grid.ofRows
private theorem box27686_7_gram213_left_eq : splitChild? row27686Orientation.signs box27686_7_gram213_run0 0 0 1 10 (87828585099816) false = box27686_7_gram213_left := by decide +kernel

private def box27686_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram213_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram213_right : Option (Grid 12) := box27686_7_gram213_rightRows.map Grid.ofRows
private theorem box27686_7_gram213_right_eq : splitChild? row27686Orientation.signs box27686_7_gram213_run0 0 0 1 10 (87828585099816) true = box27686_7_gram213_right := by decide +kernel

private def box27686_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram213_left.bind (run row27686Orientation.signs 8 0x987387a19740709481749783847387a1))).map Grid.toRows)
private def box27686_7_gram214_run0 : Option (Grid 12) := box27686_7_gram214_run0Rows.map Grid.ofRows
private theorem box27686_7_gram214_run0_eq : (box27686_7_gram213_left.bind (run row27686Orientation.signs 8 0x987387a19740709481749783847387a1)) = box27686_7_gram214_run0 := by decide +kernel

private theorem box27686_7_gram214_run : box27686_7_gram213_left.bind (run row27686Orientation.signs 8 0x987387a19740709481749783847387a1) = box27686_7_gram214_run0 :=
  box27686_7_gram214_run0_eq

def box27686_7_gram214 : Tree 12 := .close 8 0x987387a19740709481749783847387a1
private theorem box27686_7_gram214_checked : box27686_7_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram214_run (by decide +kernel)

private def box27686_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram213_right.bind (run row27686Orientation.signs 13 0x81a77184817487938493987397a187a1987187a3a983a371a341))).map Grid.toRows)
private def box27686_7_gram215_run0 : Option (Grid 12) := box27686_7_gram215_run0Rows.map Grid.ofRows
private theorem box27686_7_gram215_run0_eq : (box27686_7_gram213_right.bind (run row27686Orientation.signs 13 0x81a77184817487938493987397a187a1987187a3a983a371a341)) = box27686_7_gram215_run0 := by decide +kernel

private theorem box27686_7_gram215_run : box27686_7_gram213_right.bind (run row27686Orientation.signs 13 0x81a77184817487938493987397a187a1987187a3a983a371a341) = box27686_7_gram215_run0 :=
  box27686_7_gram215_run0_eq

def box27686_7_gram215 : Tree 12 := .close 13 0x81a77184817487938493987397a187a1987187a3a983a371a341
private theorem box27686_7_gram215_checked : box27686_7_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram215_run (by decide +kernel)

def box27686_7_gram213 : Tree 12 := .split 17 0x8493983191739740914087a397417341403191434371a9414375a4715471a3717031 1 10 (87828585099816) box27686_7_gram214 box27686_7_gram215
private theorem box27686_7_gram213_checked : box27686_7_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram213_run box27686_7_gram213_left_eq box27686_7_gram213_right_eq box27686_7_gram214_checked box27686_7_gram215_checked

private def box27686_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram212_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a18471874198402130321084938173217387a180919871847197414031321084738173914387a143712130321043758173217387a15471327087a375a375a1a37197317031))).map Grid.toRows)
private def box27686_7_gram216_run0 : Option (Grid 12) := box27686_7_gram216_run0Rows.map Grid.ofRows
private theorem box27686_7_gram216_run0_eq : (box27686_7_gram212_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a18471874198402130321084938173217387a180919871847197414031321084738173914387a143712130321043758173217387a15471327087a375a375a1a37197317031)) = box27686_7_gram216_run0 := by decide +kernel

private def box27686_7_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram216_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a184718741))).map Grid.toRows)
private def box27686_7_gram216_run32 : Option (Grid 12) := box27686_7_gram216_run32Rows.map Grid.ofRows
private theorem box27686_7_gram216_run32_eq : (box27686_7_gram216_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a184718741)) = box27686_7_gram216_run32 := by decide +kernel

private def box27686_7_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram216_run32.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173))).map Grid.toRows)
private def box27686_7_gram216_run64 : Option (Grid 12) := box27686_7_gram216_run64Rows.map Grid.ofRows
private theorem box27686_7_gram216_run64_eq : (box27686_7_gram216_run32.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173)) = box27686_7_gram216_run64 := by decide +kernel

private def box27686_7_gram216_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram216_run64.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_7_gram216_run96 : Option (Grid 12) := box27686_7_gram216_run96Rows.map Grid.ofRows
private theorem box27686_7_gram216_run96_eq : (box27686_7_gram216_run64.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_7_gram216_run96 := by decide +kernel

private theorem box27686_7_gram216_run : box27686_7_gram212_right.bind (run row27686Orientation.signs 97 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a18471874198402130321084938173217387a180919871847197414031321084738173914387a143712130321043758173217387a15471327087a375a375a1a37197317031) = box27686_7_gram216_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a18471874198402130321084938173217387a180919871847197414031321084738173914387a143712130321043758173217387a15471327087a375a375a1a37197317031 box27686_7_gram216_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a184718741 box27686_7_gram216_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173 box27686_7_gram216_run64_eq (box27686_7_gram216_run96_eq)))

def box27686_7_gram216 : Tree 12 := .close 97 0x52b6b573b2735273b753b781b398b198b79475a398739740a38753719741914070949174b193978390838073703287a18091984091403210b3989174978390838173217387a1809184718741984091402130321091749783817321738073703287a18741213032108173217387a1847187412130321084938173217387a18471874198402130321084938173217387a180919871847197414031321084738173914387a143712130321043758173217387a15471327087a375a375a1a37197317031
private theorem box27686_7_gram216_checked : box27686_7_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram216_run (by decide +kernel)

def box27686_7_gram212 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram213 box27686_7_gram216
private theorem box27686_7_gram212_checked : box27686_7_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram212_run box27686_7_gram212_left_eq box27686_7_gram212_right_eq box27686_7_gram213_checked box27686_7_gram216_checked

private theorem box27686_7_gram217_run : box27686_7_gram211_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram211_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram211_right

private def box27686_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram217_left : Option (Grid 12) := box27686_7_gram217_leftRows.map Grid.ofRows
private theorem box27686_7_gram217_left_eq : splitChild? row27686Orientation.signs box27686_7_gram211_right 0 0 1 7 (-87828585099818) false = box27686_7_gram217_left := by decide +kernel

private def box27686_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram211_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram217_right : Option (Grid 12) := box27686_7_gram217_rightRows.map Grid.ofRows
private theorem box27686_7_gram217_right_eq : splitChild? row27686Orientation.signs box27686_7_gram211_right 0 0 1 7 (-87828585099818) true = box27686_7_gram217_right := by decide +kernel

private def box27686_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram217_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031))).map Grid.toRows)
private def box27686_7_gram218_run0 : Option (Grid 12) := box27686_7_gram218_run0Rows.map Grid.ofRows
private theorem box27686_7_gram218_run0_eq : (box27686_7_gram217_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031)) = box27686_7_gram218_run0 := by decide +kernel

private theorem box27686_7_gram218_run : box27686_7_gram217_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031) = box27686_7_gram218_run0 :=
  box27686_7_gram218_run0_eq

private def box27686_7_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram218_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram218_left : Option (Grid 12) := box27686_7_gram218_leftRows.map Grid.ofRows
private theorem box27686_7_gram218_left_eq : splitChild? row27686Orientation.signs box27686_7_gram218_run0 0 0 1 10 (87828585099816) false = box27686_7_gram218_left := by decide +kernel

private def box27686_7_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram218_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram218_right : Option (Grid 12) := box27686_7_gram218_rightRows.map Grid.ofRows
private theorem box27686_7_gram218_right_eq : splitChild? row27686Orientation.signs box27686_7_gram218_run0 0 0 1 10 (87828585099816) true = box27686_7_gram218_right := by decide +kernel

private def box27686_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram218_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371))).map Grid.toRows)
private def box27686_7_gram219_run0 : Option (Grid 12) := box27686_7_gram219_run0Rows.map Grid.ofRows
private theorem box27686_7_gram219_run0_eq : (box27686_7_gram218_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371)) = box27686_7_gram219_run0 := by decide +kernel

private theorem box27686_7_gram219_run : box27686_7_gram218_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371) = box27686_7_gram219_run0 :=
  box27686_7_gram219_run0_eq

def box27686_7_gram219 : Tree 12 := .close 10 0x87a187418490981084738173807387a187a3a371
private theorem box27686_7_gram219_checked : box27686_7_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram219_run (by decide +kernel)

private def box27686_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram218_right.bind (run row27686Orientation.signs 19 0xa981a97198719731917481748493978387a1981084a585738173807387a187a3a34154a1a471))).map Grid.toRows)
private def box27686_7_gram220_run0 : Option (Grid 12) := box27686_7_gram220_run0Rows.map Grid.ofRows
private theorem box27686_7_gram220_run0_eq : (box27686_7_gram218_right.bind (run row27686Orientation.signs 19 0xa981a97198719731917481748493978387a1981084a585738173807387a187a3a34154a1a471)) = box27686_7_gram220_run0 := by decide +kernel

private theorem box27686_7_gram220_run : box27686_7_gram218_right.bind (run row27686Orientation.signs 19 0xa981a97198719731917481748493978387a1981084a585738173807387a187a3a34154a1a471) = box27686_7_gram220_run0 :=
  box27686_7_gram220_run0_eq

def box27686_7_gram220 : Tree 12 := .close 19 0xa981a97198719731917481748493978387a1981084a585738173807387a187a3a34154a1a471
private theorem box27686_7_gram220_checked : box27686_7_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram220_run (by decide +kernel)

def box27686_7_gram218 : Tree 12 := .split 7 0x849391434371437575a154717031 1 10 (87828585099816) box27686_7_gram219 box27686_7_gram220
private theorem box27686_7_gram218_checked : box27686_7_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram218_run box27686_7_gram218_left_eq box27686_7_gram218_right_eq box27686_7_gram219_checked box27686_7_gram220_checked

private def box27686_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram217_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_7_gram221_run0 : Option (Grid 12) := box27686_7_gram221_run0Rows.map Grid.ofRows
private theorem box27686_7_gram221_run0_eq : (box27686_7_gram217_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_7_gram221_run0 := by decide +kernel

private theorem box27686_7_gram221_run : box27686_7_gram217_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_7_gram221_run0 :=
  box27686_7_gram221_run0_eq

private def box27686_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram221_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram221_left : Option (Grid 12) := box27686_7_gram221_leftRows.map Grid.ofRows
private theorem box27686_7_gram221_left_eq : splitChild? row27686Orientation.signs box27686_7_gram221_run0 0 0 1 10 (87828585099816) false = box27686_7_gram221_left := by decide +kernel

private def box27686_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram221_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram221_right : Option (Grid 12) := box27686_7_gram221_rightRows.map Grid.ofRows
private theorem box27686_7_gram221_right_eq : splitChild? row27686Orientation.signs box27686_7_gram221_run0 0 0 1 10 (87828585099816) true = box27686_7_gram221_right := by decide +kernel

private def box27686_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram221_left.bind (run row27686Orientation.signs 23 0x817487a184909810917484939783817380739853954387a185a185715371437195414375817387a175a154a1a471))).map Grid.toRows)
private def box27686_7_gram222_run0 : Option (Grid 12) := box27686_7_gram222_run0Rows.map Grid.ofRows
private theorem box27686_7_gram222_run0_eq : (box27686_7_gram221_left.bind (run row27686Orientation.signs 23 0x817487a184909810917484939783817380739853954387a185a185715371437195414375817387a175a154a1a471)) = box27686_7_gram222_run0 := by decide +kernel

private theorem box27686_7_gram222_run : box27686_7_gram221_left.bind (run row27686Orientation.signs 23 0x817487a184909810917484939783817380739853954387a185a185715371437195414375817387a175a154a1a471) = box27686_7_gram222_run0 :=
  box27686_7_gram222_run0_eq

def box27686_7_gram222 : Tree 12 := .close 23 0x817487a184909810917484939783817380739853954387a185a185715371437195414375817387a175a154a1a471
private theorem box27686_7_gram222_checked : box27686_7_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram222_run (by decide +kernel)

private def box27686_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram221_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781537187413210b398b198b7948493b19398739173817397312130b3989174978387a19731984091748493978381732173807387a18471981084738173807391434371437587a175a154a1a471))).map Grid.toRows)
private def box27686_7_gram223_run0 : Option (Grid 12) := box27686_7_gram223_run0Rows.map Grid.ofRows
private theorem box27686_7_gram223_run0_eq : (box27686_7_gram221_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781537187413210b398b198b7948493b19398739173817397312130b3989174978387a19731984091748493978381732173807387a18471981084738173807391434371437587a175a154a1a471)) = box27686_7_gram223_run0 := by decide +kernel

private def box27686_7_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram223_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b753b781537187413210b398b198b794))).map Grid.toRows)
private def box27686_7_gram223_run32 : Option (Grid 12) := box27686_7_gram223_run32Rows.map Grid.ofRows
private theorem box27686_7_gram223_run32_eq : (box27686_7_gram223_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b753b781537187413210b398b198b794)) = box27686_7_gram223_run32 := by decide +kernel

private theorem box27686_7_gram223_run : box27686_7_gram221_right.bind (run row27686Orientation.signs 44 0x52b6b573b2735273b753b781537187413210b398b198b7948493b19398739173817397312130b3989174978387a19731984091748493978381732173807387a18471981084738173807391434371437587a175a154a1a471) = box27686_7_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b573b2735273b753b781537187413210b398b198b7948493b19398739173817397312130b3989174978387a19731984091748493978381732173807387a18471981084738173807391434371437587a175a154a1a471 box27686_7_gram223_run0_eq (box27686_7_gram223_run32_eq)

def box27686_7_gram223 : Tree 12 := .close 44 0x52b6b573b2735273b753b781537187413210b398b198b7948493b19398739173817397312130b3989174978387a19731984091748493978381732173807387a18471981084738173807391434371437587a175a154a1a471
private theorem box27686_7_gram223_checked : box27686_7_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram223_run (by decide +kernel)

def box27686_7_gram221 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (87828585099816) box27686_7_gram222 box27686_7_gram223
private theorem box27686_7_gram221_checked : box27686_7_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram221_run box27686_7_gram221_left_eq box27686_7_gram221_right_eq box27686_7_gram222_checked box27686_7_gram223_checked

def box27686_7_gram217 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram218 box27686_7_gram221
private theorem box27686_7_gram217_checked : box27686_7_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram217_run box27686_7_gram217_left_eq box27686_7_gram217_right_eq box27686_7_gram218_checked box27686_7_gram221_checked

def box27686_7_gram211 : Tree 12 := .split 1 0x75a1 3 7 (-11866337580396) box27686_7_gram212 box27686_7_gram217
private theorem box27686_7_gram211_checked : box27686_7_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram211_run box27686_7_gram211_left_eq box27686_7_gram211_right_eq box27686_7_gram212_checked box27686_7_gram217_checked

def box27686_7_gram199 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram200 box27686_7_gram211
private theorem box27686_7_gram199_checked : box27686_7_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram199_run box27686_7_gram199_left_eq box27686_7_gram199_right_eq box27686_7_gram200_checked box27686_7_gram211_checked

private def box27686_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram198_right.bind (run row27686Orientation.signs 32 0x2173713273212130321021732130321021737321213032102173732121303210a2732173a3717321213032102173713221303210217321303210217332707031))).map Grid.toRows)
private def box27686_7_gram224_run0 : Option (Grid 12) := box27686_7_gram224_run0Rows.map Grid.ofRows
private theorem box27686_7_gram224_run0_eq : (box27686_7_gram198_right.bind (run row27686Orientation.signs 32 0x2173713273212130321021732130321021737321213032102173732121303210a2732173a3717321213032102173713221303210217321303210217332707031)) = box27686_7_gram224_run0 := by decide +kernel

private theorem box27686_7_gram224_run : box27686_7_gram198_right.bind (run row27686Orientation.signs 32 0x2173713273212130321021732130321021737321213032102173732121303210a2732173a3717321213032102173713221303210217321303210217332707031) = box27686_7_gram224_run0 :=
  box27686_7_gram224_run0_eq

private def box27686_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram224_run0 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram224_left : Option (Grid 12) := box27686_7_gram224_leftRows.map Grid.ofRows
private theorem box27686_7_gram224_left_eq : splitChild? row27686Orientation.signs box27686_7_gram224_run0 0 0 1 10 (64341176766531) false = box27686_7_gram224_left := by decide +kernel

private def box27686_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram224_run0 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram224_right : Option (Grid 12) := box27686_7_gram224_rightRows.map Grid.ofRows
private theorem box27686_7_gram224_right_eq : splitChild? row27686Orientation.signs box27686_7_gram224_run0 0 0 1 10 (64341176766531) true = box27686_7_gram224_right := by decide +kernel

private def box27686_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram224_left.bind (run row27686Orientation.signs 32 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a941974142314031862184909180981091749783827381738073713287a143717321984092302130321084a781732173807363724372703287a142a1a4718471a27142317031732121303210))).map Grid.toRows)
private def box27686_7_gram225_run0 : Option (Grid 12) := box27686_7_gram225_run0Rows.map Grid.ofRows
private theorem box27686_7_gram225_run0_eq : (box27686_7_gram224_left.bind (run row27686Orientation.signs 32 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a941974142314031862184909180981091749783827381738073713287a143717321984092302130321084a781732173807363724372703287a142a1a4718471a27142317031732121303210)) = box27686_7_gram225_run0 := by decide +kernel

private def box27686_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram225_run0.bind (run row27686Orientation.signs 32 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a94197414231403186218490))).map Grid.toRows)
private def box27686_7_gram225_run32 : Option (Grid 12) := box27686_7_gram225_run32Rows.map Grid.ofRows
private theorem box27686_7_gram225_run32_eq : (box27686_7_gram225_run0.bind (run row27686Orientation.signs 32 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a94197414231403186218490)) = box27686_7_gram225_run32 := by decide +kernel

private def box27686_7_gram225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram225_run32.bind (run row27686Orientation.signs 22 0xb29696749283b273b763b792b382638264726372763297819281428184718271974186217321849091808230))).map Grid.toRows)
private def box27686_7_gram225_run64 : Option (Grid 12) := box27686_7_gram225_run64Rows.map Grid.ofRows
private theorem box27686_7_gram225_run64_eq : (box27686_7_gram225_run32.bind (run row27686Orientation.signs 22 0xb29696749283b273b763b792b382638264726372763297819281428184718271974186217321849091808230)) = box27686_7_gram225_run64 := by decide +kernel

private theorem box27686_7_gram225_run : box27686_7_gram224_left.bind (run row27686Orientation.signs 86 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a941974142314031862184909180981091749783827381738073713287a143717321984092302130321084a781732173807363724372703287a142a1a4718471a27142317031732121303210) = box27686_7_gram225_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a941974142314031862184909180981091749783827381738073713287a143717321984092302130321084a781732173807363724372703287a142a1a4718471a27142317031732121303210 box27686_7_gram225_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a94197414231403186218490 box27686_7_gram225_run32_eq (box27686_7_gram225_run64_eq))

def box27686_7_gram225 : Tree 12 := .close 86 0xb29696749283b273b763b792b3826382647263727632978192814281847182719741862173218490918082309810921086b963b996b8b398b794b294718492749174978390838273917381739672803287a192a18091a98197818471a2718271a941974142314031862184909180981091749783827381738073713287a143717321984092302130321084a781732173807363724372703287a142a1a4718471a27142317031732121303210
private theorem box27686_7_gram225_checked : box27686_7_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram225_run (by decide +kernel)

private def box27686_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram224_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a382738173217363724372713287a175a1a371537142317321213032108173217380734372713287a175a14231703173212130321043a787a32173a471a37121303210))).map Grid.toRows)
private def box27686_7_gram226_run0 : Option (Grid 12) := box27686_7_gram226_run0Rows.map Grid.ofRows
private theorem box27686_7_gram226_run0_eq : (box27686_7_gram224_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a382738173217363724372713287a175a1a371537142317321213032108173217380734372713287a175a14231703173212130321043a787a32173a471a37121303210)) = box27686_7_gram226_run0 := by decide +kernel

private def box27686_7_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram226_run0.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a38273))).map Grid.toRows)
private def box27686_7_gram226_run32 : Option (Grid 12) := box27686_7_gram226_run32Rows.map Grid.ofRows
private theorem box27686_7_gram226_run32_eq : (box27686_7_gram226_run0.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a38273)) = box27686_7_gram226_run32 := by decide +kernel

private theorem box27686_7_gram226_run : box27686_7_gram224_right.bind (run row27686Orientation.signs 64 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a382738173217363724372713287a175a1a371537142317321213032108173217380734372713287a175a14231703173212130321043a787a32173a471a37121303210) = box27686_7_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a382738173217363724372713287a175a1a371537142317321213032108173217380734372713287a175a14231703173212130321043a787a32173a471a37121303210 box27686_7_gram226_run0_eq (box27686_7_gram226_run32_eq)

private def box27686_7_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram226_run32 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram226_left : Option (Grid 12) := box27686_7_gram226_leftRows.map Grid.ofRows
private theorem box27686_7_gram226_left_eq : splitChild? row27686Orientation.signs box27686_7_gram226_run32 0 0 1 10 (87828585099816) false = box27686_7_gram226_left := by decide +kernel

private def box27686_7_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram226_run32 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram226_right : Option (Grid 12) := box27686_7_gram226_rightRows.map Grid.ofRows
private theorem box27686_7_gram226_right_eq : splitChild? row27686Orientation.signs box27686_7_gram226_run32 0 0 1 10 (87828585099816) true = box27686_7_gram226_right := by decide +kernel

private def box27686_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram226_left.bind (run row27686Orientation.signs 32 0x98b696a5a9749574956296a154a1a981a481a9719731a6218621849096b8a685a97492749174978385736152803287a1857186219840827352738173807387a175a184a1a471a271))).map Grid.toRows)
private def box27686_7_gram227_run0 : Option (Grid 12) := box27686_7_gram227_run0Rows.map Grid.ofRows
private theorem box27686_7_gram227_run0_eq : (box27686_7_gram226_left.bind (run row27686Orientation.signs 32 0x98b696a5a9749574956296a154a1a981a481a9719731a6218621849096b8a685a97492749174978385736152803287a1857186219840827352738173807387a175a184a1a471a271)) = box27686_7_gram227_run0 := by decide +kernel

private def box27686_7_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram227_run0.bind (run row27686Orientation.signs 4 0x98b696a5a9749574))).map Grid.toRows)
private def box27686_7_gram227_run32 : Option (Grid 12) := box27686_7_gram227_run32Rows.map Grid.ofRows
private theorem box27686_7_gram227_run32_eq : (box27686_7_gram227_run0.bind (run row27686Orientation.signs 4 0x98b696a5a9749574)) = box27686_7_gram227_run32 := by decide +kernel

private theorem box27686_7_gram227_run : box27686_7_gram226_left.bind (run row27686Orientation.signs 36 0x98b696a5a9749574956296a154a1a981a481a9719731a6218621849096b8a685a97492749174978385736152803287a1857186219840827352738173807387a175a184a1a471a271) = box27686_7_gram227_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696a5a9749574956296a154a1a981a481a9719731a6218621849096b8a685a97492749174978385736152803287a1857186219840827352738173807387a175a184a1a471a271 box27686_7_gram227_run0_eq (box27686_7_gram227_run32_eq)

def box27686_7_gram227 : Tree 12 := .close 36 0x98b696a5a9749574956296a154a1a981a481a9719731a6218621849096b8a685a97492749174978385736152803287a1857186219840827352738173807387a175a184a1a471a271
private theorem box27686_7_gram227_checked : box27686_7_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram226_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram227_run (by decide +kernel)

private def box27686_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram226_right.bind (run row27686Orientation.signs 32 0x326563946493527364926432967153719761973176216321961096b861a59274917475a3978376a26052763287a197315031a62186215021984091749783827352738173807363526152803287a184715371a321984082735273817387a175a18471a371a271))).map Grid.toRows)
private def box27686_7_gram228_run0 : Option (Grid 12) := box27686_7_gram228_run0Rows.map Grid.ofRows
private theorem box27686_7_gram228_run0_eq : (box27686_7_gram226_right.bind (run row27686Orientation.signs 32 0x326563946493527364926432967153719761973176216321961096b861a59274917475a3978376a26052763287a197315031a62186215021984091749783827352738173807363526152803287a184715371a321984082735273817387a175a18471a371a271)) = box27686_7_gram228_run0 := by decide +kernel

private def box27686_7_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram228_run0.bind (run row27686Orientation.signs 19 0x326563946493527364926432967153719761973176216321961096b861a59274917475a39783))).map Grid.toRows)
private def box27686_7_gram228_run32 : Option (Grid 12) := box27686_7_gram228_run32Rows.map Grid.ofRows
private theorem box27686_7_gram228_run32_eq : (box27686_7_gram228_run0.bind (run row27686Orientation.signs 19 0x326563946493527364926432967153719761973176216321961096b861a59274917475a39783)) = box27686_7_gram228_run32 := by decide +kernel

private theorem box27686_7_gram228_run : box27686_7_gram226_right.bind (run row27686Orientation.signs 51 0x326563946493527364926432967153719761973176216321961096b861a59274917475a3978376a26052763287a197315031a62186215021984091749783827352738173807363526152803287a184715371a321984082735273817387a175a18471a371a271) = box27686_7_gram228_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x326563946493527364926432967153719761973176216321961096b861a59274917475a3978376a26052763287a197315031a62186215021984091749783827352738173807363526152803287a184715371a321984082735273817387a175a18471a371a271 box27686_7_gram228_run0_eq (box27686_7_gram228_run32_eq)

def box27686_7_gram228 : Tree 12 := .close 51 0x326563946493527364926432967153719761973176216321961096b861a59274917475a3978376a26052763287a197315031a62186215021984091749783827352738173807363526152803287a184715371a321984082735273817387a175a18471a371a271
private theorem box27686_7_gram228_checked : box27686_7_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram226_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram228_run (by decide +kernel)

def box27686_7_gram226 : Tree 12 := .split 64 0x817387a1817387a1817387a18493817387a143714231403173219840213032108173217384327132803287a18471537143714271423173212130321075a382738173217363724372713287a175a1a371537142317321213032108173217380734372713287a175a14231703173212130321043a787a32173a471a37121303210 1 10 (87828585099816) box27686_7_gram227 box27686_7_gram228
private theorem box27686_7_gram226_checked : box27686_7_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram226_run box27686_7_gram226_left_eq box27686_7_gram226_right_eq box27686_7_gram227_checked box27686_7_gram228_checked

def box27686_7_gram224 : Tree 12 := .split 32 0x2173713273212130321021732130321021737321213032102173732121303210a2732173a3717321213032102173713221303210217321303210217332707031 1 10 (64341176766531) box27686_7_gram225 box27686_7_gram226
private theorem box27686_7_gram224_checked : box27686_7_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram224_run box27686_7_gram224_left_eq box27686_7_gram224_right_eq box27686_7_gram225_checked box27686_7_gram226_checked

def box27686_7_gram198 : Tree 12 := .split 1 0x7032 1 7 (-64341176766532) box27686_7_gram199 box27686_7_gram224
private theorem box27686_7_gram198_checked : box27686_7_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram198_run box27686_7_gram198_left_eq box27686_7_gram198_right_eq box27686_7_gram199_checked box27686_7_gram224_checked

def box27686_7_gram182 : Tree 12 := .split 0 0x0 3 7 (-35992111396689) box27686_7_gram183 box27686_7_gram198
theorem box27686_7_gram182_checked : box27686_7_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram182_run box27686_7_gram182_left_eq box27686_7_gram182_right_eq box27686_7_gram183_checked box27686_7_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
