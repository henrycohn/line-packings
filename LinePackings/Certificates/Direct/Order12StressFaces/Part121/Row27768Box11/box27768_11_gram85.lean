module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds

/-! # Gram checks for row 27768 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram55_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_11_gram85_run0 : Option (Grid 12) := box27768_11_gram85_run0Rows.map Grid.ofRows
private theorem box27768_11_gram85_run0_eq : (box27768_11_gram55_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_11_gram85_run0 := by decide +kernel

private theorem box27768_11_gram85_run : box27768_11_gram55_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_11_gram85_run0 :=
  box27768_11_gram85_run0_eq

private def box27768_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram85_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
private def box27768_11_gram85_left : Option (Grid 12) := box27768_11_gram85_leftRows.map Grid.ofRows
private theorem box27768_11_gram85_left_eq : splitChild? row27768Orientation.signs box27768_11_gram85_run0 0 0 1 2 (57732647687771) false = box27768_11_gram85_left := by decide +kernel

private def box27768_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram85_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
private def box27768_11_gram85_right : Option (Grid 12) := box27768_11_gram85_rightRows.map Grid.ofRows
private theorem box27768_11_gram85_right_eq : splitChild? row27768Orientation.signs box27768_11_gram85_run0 0 0 1 2 (57732647687771) true = box27768_11_gram85_right := by decide +kernel

private theorem box27768_11_gram86_run : box27768_11_gram85_left.bind (run row27768Orientation.signs 0 0x0) = box27768_11_gram85_left :=
  run_from_zero row27768Orientation.signs 0 box27768_11_gram85_left

private def box27768_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram85_left 0 0 0 5 (185896485884338) false).map Grid.toRows)
private def box27768_11_gram86_left : Option (Grid 12) := box27768_11_gram86_leftRows.map Grid.ofRows
private theorem box27768_11_gram86_left_eq : splitChild? row27768Orientation.signs box27768_11_gram85_left 0 0 0 5 (185896485884338) false = box27768_11_gram86_left := by decide +kernel

private def box27768_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_11_gram85_left 0 0 0 5 (185896485884338) true).map Grid.toRows)
private def box27768_11_gram86_right : Option (Grid 12) := box27768_11_gram86_rightRows.map Grid.ofRows
private theorem box27768_11_gram86_right_eq : splitChild? row27768Orientation.signs box27768_11_gram85_left 0 0 0 5 (185896485884338) true = box27768_11_gram86_right := by decide +kernel

private def box27768_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram86_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_11_gram87_run0 : Option (Grid 12) := box27768_11_gram87_run0Rows.map Grid.ofRows
private theorem box27768_11_gram87_run0_eq : (box27768_11_gram86_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_11_gram87_run0 := by decide +kernel

private theorem box27768_11_gram87_run : box27768_11_gram86_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_11_gram87_run0 :=
  box27768_11_gram87_run0_eq

def box27768_11_gram87 : Tree 12 := .close 3 0x304143505310
private theorem box27768_11_gram87_checked : box27768_11_gram87.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box27768_11_gram87_run (by decide +kernel)

private def box27768_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram86_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_11_gram88_run0 : Option (Grid 12) := box27768_11_gram88_run0Rows.map Grid.ofRows
private theorem box27768_11_gram88_run0_eq : (box27768_11_gram86_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_11_gram88_run0 := by decide +kernel

private theorem box27768_11_gram88_run : box27768_11_gram86_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_11_gram88_run0 :=
  box27768_11_gram88_run0_eq

def box27768_11_gram88 : Tree 12 := .close 3 0x543143505310
private theorem box27768_11_gram88_checked : box27768_11_gram88.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram88_run (by decide +kernel)

def box27768_11_gram86 : Tree 12 := .split 0 0x0 0 5 (185896485884338) box27768_11_gram87 box27768_11_gram88
private theorem box27768_11_gram86_checked : box27768_11_gram86.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram86_run box27768_11_gram86_left_eq box27768_11_gram86_right_eq box27768_11_gram87_checked box27768_11_gram88_checked

private def box27768_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_11_gram85_right.bind (run row27768Orientation.signs 4 0x521021a552a15210))).map Grid.toRows)
private def box27768_11_gram89_run0 : Option (Grid 12) := box27768_11_gram89_run0Rows.map Grid.ofRows
private theorem box27768_11_gram89_run0_eq : (box27768_11_gram85_right.bind (run row27768Orientation.signs 4 0x521021a552a15210)) = box27768_11_gram89_run0 := by decide +kernel

private theorem box27768_11_gram89_run : box27768_11_gram85_right.bind (run row27768Orientation.signs 4 0x521021a552a15210) = box27768_11_gram89_run0 :=
  box27768_11_gram89_run0_eq

def box27768_11_gram89 : Tree 12 := .close 4 0x521021a552a15210
private theorem box27768_11_gram89_checked : box27768_11_gram89.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box27768_11_gram89_run (by decide +kernel)

def box27768_11_gram85 : Tree 12 := .split 2 0x43904051 1 2 (57732647687771) box27768_11_gram86 box27768_11_gram89
theorem box27768_11_gram85_checked : box27768_11_gram85.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram85_run box27768_11_gram85_left_eq box27768_11_gram85_right_eq box27768_11_gram86_checked box27768_11_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
