module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram53_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_10_gram83_run0 : Option (Grid 12) := box27768_10_gram83_run0Rows.map Grid.ofRows
private theorem box27768_10_gram83_run0_eq : (box27768_10_gram53_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_10_gram83_run0 := by decide +kernel

private theorem box27768_10_gram83_run : box27768_10_gram53_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_10_gram83_run0 :=
  box27768_10_gram83_run0_eq

private def box27768_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram83_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
private def box27768_10_gram83_left : Option (Grid 12) := box27768_10_gram83_leftRows.map Grid.ofRows
private theorem box27768_10_gram83_left_eq : splitChild? row27768Orientation.signs box27768_10_gram83_run0 0 0 1 2 (56778060745488) false = box27768_10_gram83_left := by decide +kernel

private def box27768_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram83_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
private def box27768_10_gram83_right : Option (Grid 12) := box27768_10_gram83_rightRows.map Grid.ofRows
private theorem box27768_10_gram83_right_eq : splitChild? row27768Orientation.signs box27768_10_gram83_run0 0 0 1 2 (56778060745488) true = box27768_10_gram83_right := by decide +kernel

private theorem box27768_10_gram84_run : box27768_10_gram83_left.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram83_left :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram83_left

private def box27768_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram83_left 0 0 0 5 (185444990900470) false).map Grid.toRows)
private def box27768_10_gram84_left : Option (Grid 12) := box27768_10_gram84_leftRows.map Grid.ofRows
private theorem box27768_10_gram84_left_eq : splitChild? row27768Orientation.signs box27768_10_gram83_left 0 0 0 5 (185444990900470) false = box27768_10_gram84_left := by decide +kernel

private def box27768_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram83_left 0 0 0 5 (185444990900470) true).map Grid.toRows)
private def box27768_10_gram84_right : Option (Grid 12) := box27768_10_gram84_rightRows.map Grid.ofRows
private theorem box27768_10_gram84_right_eq : splitChild? row27768Orientation.signs box27768_10_gram83_left 0 0 0 5 (185444990900470) true = box27768_10_gram84_right := by decide +kernel

private def box27768_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram84_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_10_gram85_run0 : Option (Grid 12) := box27768_10_gram85_run0Rows.map Grid.ofRows
private theorem box27768_10_gram85_run0_eq : (box27768_10_gram84_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_10_gram85_run0 := by decide +kernel

private theorem box27768_10_gram85_run : box27768_10_gram84_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_10_gram85_run0 :=
  box27768_10_gram85_run0_eq

def box27768_10_gram85 : Tree 12 := .close 3 0x304143505310
private theorem box27768_10_gram85_checked : box27768_10_gram85.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram85_run (by decide +kernel)

private def box27768_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram84_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_10_gram86_run0 : Option (Grid 12) := box27768_10_gram86_run0Rows.map Grid.ofRows
private theorem box27768_10_gram86_run0_eq : (box27768_10_gram84_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_10_gram86_run0 := by decide +kernel

private theorem box27768_10_gram86_run : box27768_10_gram84_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_10_gram86_run0 :=
  box27768_10_gram86_run0_eq

def box27768_10_gram86 : Tree 12 := .close 3 0x543143505310
private theorem box27768_10_gram86_checked : box27768_10_gram86.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram86_run (by decide +kernel)

def box27768_10_gram84 : Tree 12 := .split 0 0x0 0 5 (185444990900470) box27768_10_gram85 box27768_10_gram86
private theorem box27768_10_gram84_checked : box27768_10_gram84.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram84_run box27768_10_gram84_left_eq box27768_10_gram84_right_eq box27768_10_gram85_checked box27768_10_gram86_checked

private def box27768_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram83_right.bind (run row27768Orientation.signs 4 0x521021a552a15210))).map Grid.toRows)
private def box27768_10_gram87_run0 : Option (Grid 12) := box27768_10_gram87_run0Rows.map Grid.ofRows
private theorem box27768_10_gram87_run0_eq : (box27768_10_gram83_right.bind (run row27768Orientation.signs 4 0x521021a552a15210)) = box27768_10_gram87_run0 := by decide +kernel

private theorem box27768_10_gram87_run : box27768_10_gram83_right.bind (run row27768Orientation.signs 4 0x521021a552a15210) = box27768_10_gram87_run0 :=
  box27768_10_gram87_run0_eq

def box27768_10_gram87 : Tree 12 := .close 4 0x521021a552a15210
private theorem box27768_10_gram87_checked : box27768_10_gram87.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram87_run (by decide +kernel)

def box27768_10_gram83 : Tree 12 := .split 2 0x43904051 1 2 (56778060745488) box27768_10_gram84 box27768_10_gram87
theorem box27768_10_gram83_checked : box27768_10_gram83.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram83_run box27768_10_gram83_left_eq box27768_10_gram83_right_eq box27768_10_gram84_checked box27768_10_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
