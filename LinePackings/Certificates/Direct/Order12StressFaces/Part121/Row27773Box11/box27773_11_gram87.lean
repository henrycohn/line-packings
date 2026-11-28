module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram55_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_11_gram87_run0 : Option (Grid 12) := box27773_11_gram87_run0Rows.map Grid.ofRows
private theorem box27773_11_gram87_run0_eq : (box27773_11_gram55_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_11_gram87_run0 := by decide +kernel

private theorem box27773_11_gram87_run : box27773_11_gram55_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_11_gram87_run0 :=
  box27773_11_gram87_run0_eq

private def box27773_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram87_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
private def box27773_11_gram87_left : Option (Grid 12) := box27773_11_gram87_leftRows.map Grid.ofRows
private theorem box27773_11_gram87_left_eq : splitChild? row27773Orientation.signs box27773_11_gram87_run0 0 0 1 2 (57732647687771) false = box27773_11_gram87_left := by decide +kernel

private def box27773_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram87_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
private def box27773_11_gram87_right : Option (Grid 12) := box27773_11_gram87_rightRows.map Grid.ofRows
private theorem box27773_11_gram87_right_eq : splitChild? row27773Orientation.signs box27773_11_gram87_run0 0 0 1 2 (57732647687771) true = box27773_11_gram87_right := by decide +kernel

private theorem box27773_11_gram88_run : box27773_11_gram87_left.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram87_left :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram87_left

private def box27773_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram87_left 0 0 0 5 (185896485884338) false).map Grid.toRows)
private def box27773_11_gram88_left : Option (Grid 12) := box27773_11_gram88_leftRows.map Grid.ofRows
private theorem box27773_11_gram88_left_eq : splitChild? row27773Orientation.signs box27773_11_gram87_left 0 0 0 5 (185896485884338) false = box27773_11_gram88_left := by decide +kernel

private def box27773_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram87_left 0 0 0 5 (185896485884338) true).map Grid.toRows)
private def box27773_11_gram88_right : Option (Grid 12) := box27773_11_gram88_rightRows.map Grid.ofRows
private theorem box27773_11_gram88_right_eq : splitChild? row27773Orientation.signs box27773_11_gram87_left 0 0 0 5 (185896485884338) true = box27773_11_gram88_right := by decide +kernel

private def box27773_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram88_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_11_gram89_run0 : Option (Grid 12) := box27773_11_gram89_run0Rows.map Grid.ofRows
private theorem box27773_11_gram89_run0_eq : (box27773_11_gram88_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_11_gram89_run0 := by decide +kernel

private theorem box27773_11_gram89_run : box27773_11_gram88_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_11_gram89_run0 :=
  box27773_11_gram89_run0_eq

def box27773_11_gram89 : Tree 12 := .close 3 0x304143505310
private theorem box27773_11_gram89_checked : box27773_11_gram89.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram89_run (by decide +kernel)

private def box27773_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram88_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_11_gram90_run0 : Option (Grid 12) := box27773_11_gram90_run0Rows.map Grid.ofRows
private theorem box27773_11_gram90_run0_eq : (box27773_11_gram88_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_11_gram90_run0 := by decide +kernel

private theorem box27773_11_gram90_run : box27773_11_gram88_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_11_gram90_run0 :=
  box27773_11_gram90_run0_eq

def box27773_11_gram90 : Tree 12 := .close 3 0x543143505310
private theorem box27773_11_gram90_checked : box27773_11_gram90.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram90_run (by decide +kernel)

def box27773_11_gram88 : Tree 12 := .split 0 0x0 0 5 (185896485884338) box27773_11_gram89 box27773_11_gram90
private theorem box27773_11_gram88_checked : box27773_11_gram88.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram88_run box27773_11_gram88_left_eq box27773_11_gram88_right_eq box27773_11_gram89_checked box27773_11_gram90_checked

private def box27773_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram87_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_11_gram91_run0 : Option (Grid 12) := box27773_11_gram91_run0Rows.map Grid.ofRows
private theorem box27773_11_gram91_run0_eq : (box27773_11_gram87_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_11_gram91_run0 := by decide +kernel

private theorem box27773_11_gram91_run : box27773_11_gram87_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_11_gram91_run0 :=
  box27773_11_gram91_run0_eq

def box27773_11_gram91 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_11_gram91_checked : box27773_11_gram91.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram91_run (by decide +kernel)

def box27773_11_gram87 : Tree 12 := .split 2 0x43904051 1 2 (57732647687771) box27773_11_gram88 box27773_11_gram91
theorem box27773_11_gram87_checked : box27773_11_gram87.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram87_run box27773_11_gram87_left_eq box27773_11_gram87_right_eq box27773_11_gram88_checked box27773_11_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
