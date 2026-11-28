module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram49_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_10_gram75_run0 : Option (Grid 12) := box27773_10_gram75_run0Rows.map Grid.ofRows
private theorem box27773_10_gram75_run0_eq : (box27773_10_gram49_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_10_gram75_run0 := by decide +kernel

private theorem box27773_10_gram75_run : box27773_10_gram49_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_10_gram75_run0 :=
  box27773_10_gram75_run0_eq

private def box27773_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram75_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
private def box27773_10_gram75_left : Option (Grid 12) := box27773_10_gram75_leftRows.map Grid.ofRows
private theorem box27773_10_gram75_left_eq : splitChild? row27773Orientation.signs box27773_10_gram75_run0 0 0 1 2 (56778060745488) false = box27773_10_gram75_left := by decide +kernel

private def box27773_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram75_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
private def box27773_10_gram75_right : Option (Grid 12) := box27773_10_gram75_rightRows.map Grid.ofRows
private theorem box27773_10_gram75_right_eq : splitChild? row27773Orientation.signs box27773_10_gram75_run0 0 0 1 2 (56778060745488) true = box27773_10_gram75_right := by decide +kernel

private theorem box27773_10_gram76_run : box27773_10_gram75_left.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram75_left :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram75_left

private def box27773_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram75_left 0 0 0 5 (185444990900470) false).map Grid.toRows)
private def box27773_10_gram76_left : Option (Grid 12) := box27773_10_gram76_leftRows.map Grid.ofRows
private theorem box27773_10_gram76_left_eq : splitChild? row27773Orientation.signs box27773_10_gram75_left 0 0 0 5 (185444990900470) false = box27773_10_gram76_left := by decide +kernel

private def box27773_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram75_left 0 0 0 5 (185444990900470) true).map Grid.toRows)
private def box27773_10_gram76_right : Option (Grid 12) := box27773_10_gram76_rightRows.map Grid.ofRows
private theorem box27773_10_gram76_right_eq : splitChild? row27773Orientation.signs box27773_10_gram75_left 0 0 0 5 (185444990900470) true = box27773_10_gram76_right := by decide +kernel

private def box27773_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram76_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_10_gram77_run0 : Option (Grid 12) := box27773_10_gram77_run0Rows.map Grid.ofRows
private theorem box27773_10_gram77_run0_eq : (box27773_10_gram76_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_10_gram77_run0 := by decide +kernel

private theorem box27773_10_gram77_run : box27773_10_gram76_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_10_gram77_run0 :=
  box27773_10_gram77_run0_eq

def box27773_10_gram77 : Tree 12 := .close 3 0x304143505310
private theorem box27773_10_gram77_checked : box27773_10_gram77.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram77_run (by decide +kernel)

private def box27773_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram76_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_10_gram78_run0 : Option (Grid 12) := box27773_10_gram78_run0Rows.map Grid.ofRows
private theorem box27773_10_gram78_run0_eq : (box27773_10_gram76_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_10_gram78_run0 := by decide +kernel

private theorem box27773_10_gram78_run : box27773_10_gram76_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_10_gram78_run0 :=
  box27773_10_gram78_run0_eq

def box27773_10_gram78 : Tree 12 := .close 3 0x543143505310
private theorem box27773_10_gram78_checked : box27773_10_gram78.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram78_run (by decide +kernel)

def box27773_10_gram76 : Tree 12 := .split 0 0x0 0 5 (185444990900470) box27773_10_gram77 box27773_10_gram78
private theorem box27773_10_gram76_checked : box27773_10_gram76.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram75_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram76_run box27773_10_gram76_left_eq box27773_10_gram76_right_eq box27773_10_gram77_checked box27773_10_gram78_checked

private def box27773_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram75_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_10_gram79_run0 : Option (Grid 12) := box27773_10_gram79_run0Rows.map Grid.ofRows
private theorem box27773_10_gram79_run0_eq : (box27773_10_gram75_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_10_gram79_run0 := by decide +kernel

private theorem box27773_10_gram79_run : box27773_10_gram75_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_10_gram79_run0 :=
  box27773_10_gram79_run0_eq

def box27773_10_gram79 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_10_gram79_checked : box27773_10_gram79.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram79_run (by decide +kernel)

def box27773_10_gram75 : Tree 12 := .split 2 0x43904051 1 2 (56778060745488) box27773_10_gram76 box27773_10_gram79
theorem box27773_10_gram75_checked : box27773_10_gram75.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram75_run box27773_10_gram75_left_eq box27773_10_gram75_right_eq box27773_10_gram76_checked box27773_10_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
