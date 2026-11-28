module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_15_gram68_run : box27928_15_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_15_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_15_gram0_right

private def box27928_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram0_right 0 0 1 6 (75285104820730) false).map Grid.toRows)
private def box27928_15_gram68_left : Option (Grid 12) := box27928_15_gram68_leftRows.map Grid.ofRows
private theorem box27928_15_gram68_left_eq : splitChild? row27928Orientation.signs box27928_15_gram0_right 0 0 1 6 (75285104820730) false = box27928_15_gram68_left := by decide +kernel

private def box27928_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram0_right 0 0 1 6 (75285104820730) true).map Grid.toRows)
private def box27928_15_gram68_right : Option (Grid 12) := box27928_15_gram68_rightRows.map Grid.ofRows
private theorem box27928_15_gram68_right_eq : splitChild? row27928Orientation.signs box27928_15_gram0_right 0 0 1 6 (75285104820730) true = box27928_15_gram68_right := by decide +kernel

private def box27928_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram68_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_15_gram69_run0 : Option (Grid 12) := box27928_15_gram69_run0Rows.map Grid.ofRows
private theorem box27928_15_gram69_run0_eq : (box27928_15_gram68_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_15_gram69_run0 := by decide +kernel

private theorem box27928_15_gram69_run : box27928_15_gram68_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_15_gram69_run0 :=
  box27928_15_gram69_run0_eq

private def box27928_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram69_run0 0 0 1 9 (156982421986005) false).map Grid.toRows)
private def box27928_15_gram69_left : Option (Grid 12) := box27928_15_gram69_leftRows.map Grid.ofRows
private theorem box27928_15_gram69_left_eq : splitChild? row27928Orientation.signs box27928_15_gram69_run0 0 0 1 9 (156982421986005) false = box27928_15_gram69_left := by decide +kernel

private def box27928_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram69_run0 0 0 1 9 (156982421986005) true).map Grid.toRows)
private def box27928_15_gram69_right : Option (Grid 12) := box27928_15_gram69_rightRows.map Grid.ofRows
private theorem box27928_15_gram69_right_eq : splitChild? row27928Orientation.signs box27928_15_gram69_run0 0 0 1 9 (156982421986005) true = box27928_15_gram69_right := by decide +kernel

private def box27928_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram69_left.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_15_gram70_run0 : Option (Grid 12) := box27928_15_gram70_run0Rows.map Grid.ofRows
private theorem box27928_15_gram70_run0_eq : (box27928_15_gram69_left.bind (run row27928Orientation.signs 1 0x9031)) = box27928_15_gram70_run0 := by decide +kernel

private theorem box27928_15_gram70_run : box27928_15_gram69_left.bind (run row27928Orientation.signs 1 0x9031) = box27928_15_gram70_run0 :=
  box27928_15_gram70_run0_eq

private def box27928_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram70_run0 0 0 1 6 (52580738387166) false).map Grid.toRows)
private def box27928_15_gram70_left : Option (Grid 12) := box27928_15_gram70_leftRows.map Grid.ofRows
private theorem box27928_15_gram70_left_eq : splitChild? row27928Orientation.signs box27928_15_gram70_run0 0 0 1 6 (52580738387166) false = box27928_15_gram70_left := by decide +kernel

private def box27928_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram70_run0 0 0 1 6 (52580738387166) true).map Grid.toRows)
private def box27928_15_gram70_right : Option (Grid 12) := box27928_15_gram70_rightRows.map Grid.ofRows
private theorem box27928_15_gram70_right_eq : splitChild? row27928Orientation.signs box27928_15_gram70_run0 0 0 1 6 (52580738387166) true = box27928_15_gram70_right := by decide +kernel

private def box27928_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram70_left.bind (run row27928Orientation.signs 2 0xa1962160))).map Grid.toRows)
private def box27928_15_gram71_run0 : Option (Grid 12) := box27928_15_gram71_run0Rows.map Grid.ofRows
private theorem box27928_15_gram71_run0_eq : (box27928_15_gram70_left.bind (run row27928Orientation.signs 2 0xa1962160)) = box27928_15_gram71_run0 := by decide +kernel

private theorem box27928_15_gram71_run : box27928_15_gram70_left.bind (run row27928Orientation.signs 2 0xa1962160) = box27928_15_gram71_run0 :=
  box27928_15_gram71_run0_eq

private def box27928_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram71_run0 0 0 1 9 (136444332251153) false).map Grid.toRows)
private def box27928_15_gram71_left : Option (Grid 12) := box27928_15_gram71_leftRows.map Grid.ofRows
private theorem box27928_15_gram71_left_eq : splitChild? row27928Orientation.signs box27928_15_gram71_run0 0 0 1 9 (136444332251153) false = box27928_15_gram71_left := by decide +kernel

private def box27928_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram71_run0 0 0 1 9 (136444332251153) true).map Grid.toRows)
private def box27928_15_gram71_right : Option (Grid 12) := box27928_15_gram71_rightRows.map Grid.ofRows
private theorem box27928_15_gram71_right_eq : splitChild? row27928Orientation.signs box27928_15_gram71_run0 0 0 1 9 (136444332251153) true = box27928_15_gram71_right := by decide +kernel

private def box27928_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram71_left.bind (run row27928Orientation.signs 10 0x32102190a391926121908193a291823190312190))).map Grid.toRows)
private def box27928_15_gram72_run0 : Option (Grid 12) := box27928_15_gram72_run0Rows.map Grid.ofRows
private theorem box27928_15_gram72_run0_eq : (box27928_15_gram71_left.bind (run row27928Orientation.signs 10 0x32102190a391926121908193a291823190312190)) = box27928_15_gram72_run0 := by decide +kernel

private theorem box27928_15_gram72_run : box27928_15_gram71_left.bind (run row27928Orientation.signs 10 0x32102190a391926121908193a291823190312190) = box27928_15_gram72_run0 :=
  box27928_15_gram72_run0_eq

private def box27928_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram72_run0 0 0 1 6 (41228555170384) false).map Grid.toRows)
private def box27928_15_gram72_left : Option (Grid 12) := box27928_15_gram72_leftRows.map Grid.ofRows
private theorem box27928_15_gram72_left_eq : splitChild? row27928Orientation.signs box27928_15_gram72_run0 0 0 1 6 (41228555170384) false = box27928_15_gram72_left := by decide +kernel

private def box27928_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram72_run0 0 0 1 6 (41228555170384) true).map Grid.toRows)
private def box27928_15_gram72_right : Option (Grid 12) := box27928_15_gram72_rightRows.map Grid.ofRows
private theorem box27928_15_gram72_right_eq : splitChild? row27928Orientation.signs box27928_15_gram72_run0 0 0 1 6 (41228555170384) true = box27928_15_gram72_right := by decide +kernel

private def box27928_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram72_left.bind (run row27928Orientation.signs 15 0x20868693829192616321213032a6a396a296a386a3958691639195616351))).map Grid.toRows)
private def box27928_15_gram73_run0 : Option (Grid 12) := box27928_15_gram73_run0Rows.map Grid.ofRows
private theorem box27928_15_gram73_run0_eq : (box27928_15_gram72_left.bind (run row27928Orientation.signs 15 0x20868693829192616321213032a6a396a296a386a3958691639195616351)) = box27928_15_gram73_run0 := by decide +kernel

private theorem box27928_15_gram73_run : box27928_15_gram72_left.bind (run row27928Orientation.signs 15 0x20868693829192616321213032a6a396a296a386a3958691639195616351) = box27928_15_gram73_run0 :=
  box27928_15_gram73_run0_eq

def box27928_15_gram73 : Tree 12 := .close 15 0x20868693829192616321213032a6a396a296a386a3958691639195616351
private theorem box27928_15_gram73_checked : box27928_15_gram73.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram73_run (by decide +kernel)

private def box27928_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram72_right.bind (run row27928Orientation.signs 5 0x91323291923132102196))).map Grid.toRows)
private def box27928_15_gram74_run0 : Option (Grid 12) := box27928_15_gram74_run0Rows.map Grid.ofRows
private theorem box27928_15_gram74_run0_eq : (box27928_15_gram72_right.bind (run row27928Orientation.signs 5 0x91323291923132102196)) = box27928_15_gram74_run0 := by decide +kernel

private theorem box27928_15_gram74_run : box27928_15_gram72_right.bind (run row27928Orientation.signs 5 0x91323291923132102196) = box27928_15_gram74_run0 :=
  box27928_15_gram74_run0_eq

def box27928_15_gram74 : Tree 12 := .close 5 0x91323291923132102196
private theorem box27928_15_gram74_checked : box27928_15_gram74.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram74_run (by decide +kernel)

def box27928_15_gram72 : Tree 12 := .split 10 0x32102190a391926121908193a291823190312190 1 6 (41228555170384) box27928_15_gram73 box27928_15_gram74
private theorem box27928_15_gram72_checked : box27928_15_gram72.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram72_run box27928_15_gram72_left_eq box27928_15_gram72_right_eq box27928_15_gram73_checked box27928_15_gram74_checked

private def box27928_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram71_right.bind (run row27928Orientation.signs 5 0x92102196926190312190))).map Grid.toRows)
private def box27928_15_gram75_run0 : Option (Grid 12) := box27928_15_gram75_run0Rows.map Grid.ofRows
private theorem box27928_15_gram75_run0_eq : (box27928_15_gram71_right.bind (run row27928Orientation.signs 5 0x92102196926190312190)) = box27928_15_gram75_run0 := by decide +kernel

private theorem box27928_15_gram75_run : box27928_15_gram71_right.bind (run row27928Orientation.signs 5 0x92102196926190312190) = box27928_15_gram75_run0 :=
  box27928_15_gram75_run0_eq

def box27928_15_gram75 : Tree 12 := .close 5 0x92102196926190312190
private theorem box27928_15_gram75_checked : box27928_15_gram75.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram75_run (by decide +kernel)

def box27928_15_gram71 : Tree 12 := .split 2 0xa1962160 1 9 (136444332251153) box27928_15_gram72 box27928_15_gram75
private theorem box27928_15_gram71_checked : box27928_15_gram71.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram71_run box27928_15_gram71_left_eq box27928_15_gram71_right_eq box27928_15_gram72_checked box27928_15_gram75_checked

private def box27928_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram70_right.bind (run row27928Orientation.signs 5 0x91322190213032102196))).map Grid.toRows)
private def box27928_15_gram76_run0 : Option (Grid 12) := box27928_15_gram76_run0Rows.map Grid.ofRows
private theorem box27928_15_gram76_run0_eq : (box27928_15_gram70_right.bind (run row27928Orientation.signs 5 0x91322190213032102196)) = box27928_15_gram76_run0 := by decide +kernel

private theorem box27928_15_gram76_run : box27928_15_gram70_right.bind (run row27928Orientation.signs 5 0x91322190213032102196) = box27928_15_gram76_run0 :=
  box27928_15_gram76_run0_eq

def box27928_15_gram76 : Tree 12 := .close 5 0x91322190213032102196
private theorem box27928_15_gram76_checked : box27928_15_gram76.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram76_run (by decide +kernel)

def box27928_15_gram70 : Tree 12 := .split 1 0x9031 1 6 (52580738387166) box27928_15_gram71 box27928_15_gram76
private theorem box27928_15_gram70_checked : box27928_15_gram70.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram70_run box27928_15_gram70_left_eq box27928_15_gram70_right_eq box27928_15_gram71_checked box27928_15_gram76_checked

private def box27928_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram69_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193))).map Grid.toRows)
private def box27928_15_gram77_run0 : Option (Grid 12) := box27928_15_gram77_run0Rows.map Grid.ofRows
private theorem box27928_15_gram77_run0_eq : (box27928_15_gram69_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193)) = box27928_15_gram77_run0 := by decide +kernel

private theorem box27928_15_gram77_run : box27928_15_gram69_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193) = box27928_15_gram77_run0 :=
  box27928_15_gram77_run0_eq

def box27928_15_gram77 : Tree 12 := .close 8 0x6031602121306120321061a92196a193
private theorem box27928_15_gram77_checked : box27928_15_gram77.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram77_run (by decide +kernel)

def box27928_15_gram69 : Tree 12 := .split 1 0x6031 1 9 (156982421986005) box27928_15_gram70 box27928_15_gram77
private theorem box27928_15_gram69_checked : box27928_15_gram69.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram69_run box27928_15_gram69_left_eq box27928_15_gram69_right_eq box27928_15_gram70_checked box27928_15_gram77_checked

private def box27928_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram68_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_15_gram78_run0 : Option (Grid 12) := box27928_15_gram78_run0Rows.map Grid.ofRows
private theorem box27928_15_gram78_run0_eq : (box27928_15_gram68_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_15_gram78_run0 := by decide +kernel

private theorem box27928_15_gram78_run : box27928_15_gram68_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_15_gram78_run0 :=
  box27928_15_gram78_run0_eq

def box27928_15_gram78 : Tree 12 := .close 2 0x31202196
private theorem box27928_15_gram78_checked : box27928_15_gram78.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram78_run (by decide +kernel)

def box27928_15_gram68 : Tree 12 := .split 0 0x0 1 6 (75285104820730) box27928_15_gram69 box27928_15_gram78
theorem box27928_15_gram68_checked : box27928_15_gram68.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram68_run box27928_15_gram68_left_eq box27928_15_gram68_right_eq box27928_15_gram69_checked box27928_15_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
