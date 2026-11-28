module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29713_4_start : Option (Grid 12) := box29713_4_startRows.map Grid.ofRows
private theorem box29713_4_start_eq : (some (angleStart row29713Pattern row29713Cuts (205265626766245, 205635062673177))) = box29713_4_start := by decide +kernel

private def box29713_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_start.bind (run row29713Orientation.signs 4 0xb6819653b891a470))).map Grid.toRows)
private def box29713_4_gram0_run0 : Option (Grid 12) := box29713_4_gram0_run0Rows.map Grid.ofRows
private theorem box29713_4_gram0_run0_eq : (box29713_4_start.bind (run row29713Orientation.signs 4 0xb6819653b891a470)) = box29713_4_gram0_run0 := by decide +kernel

private theorem box29713_4_gram0_run : box29713_4_start.bind (run row29713Orientation.signs 4 0xb6819653b891a470) = box29713_4_gram0_run0 :=
  box29713_4_gram0_run0_eq

private def box29713_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram0_run0 0 0 5 10 (-100301817273910) false).map Grid.toRows)
private def box29713_4_gram0_left : Option (Grid 12) := box29713_4_gram0_leftRows.map Grid.ofRows
private theorem box29713_4_gram0_left_eq : splitChild? row29713Orientation.signs box29713_4_gram0_run0 0 0 5 10 (-100301817273910) false = box29713_4_gram0_left := by decide +kernel

private def box29713_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram0_run0 0 0 5 10 (-100301817273910) true).map Grid.toRows)
private def box29713_4_gram0_right : Option (Grid 12) := box29713_4_gram0_rightRows.map Grid.ofRows
private theorem box29713_4_gram0_right_eq : splitChild? row29713Orientation.signs box29713_4_gram0_run0 0 0 5 10 (-100301817273910) true = box29713_4_gram0_right := by decide +kernel

private def box29713_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram0_left.bind (run row29713Orientation.signs 1 0xa153))).map Grid.toRows)
private def box29713_4_gram1_run0 : Option (Grid 12) := box29713_4_gram1_run0Rows.map Grid.ofRows
private theorem box29713_4_gram1_run0_eq : (box29713_4_gram0_left.bind (run row29713Orientation.signs 1 0xa153)) = box29713_4_gram1_run0 := by decide +kernel

private theorem box29713_4_gram1_run : box29713_4_gram0_left.bind (run row29713Orientation.signs 1 0xa153) = box29713_4_gram1_run0 :=
  box29713_4_gram1_run0_eq

private def box29713_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram1_run0 0 0 1 10 (85186820368698) false).map Grid.toRows)
private def box29713_4_gram1_left : Option (Grid 12) := box29713_4_gram1_leftRows.map Grid.ofRows
private theorem box29713_4_gram1_left_eq : splitChild? row29713Orientation.signs box29713_4_gram1_run0 0 0 1 10 (85186820368698) false = box29713_4_gram1_left := by decide +kernel

private def box29713_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram1_run0 0 0 1 10 (85186820368698) true).map Grid.toRows)
private def box29713_4_gram1_right : Option (Grid 12) := box29713_4_gram1_rightRows.map Grid.ofRows
private theorem box29713_4_gram1_right_eq : splitChild? row29713Orientation.signs box29713_4_gram1_run0 0 0 1 10 (85186820368698) true = box29713_4_gram1_right := by decide +kernel

private def box29713_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram1_left.bind (run row29713Orientation.signs 12 0x5491945195ba948694a1a541a93196ba91a3a193a9b1a931))).map Grid.toRows)
private def box29713_4_gram2_run0 : Option (Grid 12) := box29713_4_gram2_run0Rows.map Grid.ofRows
private theorem box29713_4_gram2_run0_eq : (box29713_4_gram1_left.bind (run row29713Orientation.signs 12 0x5491945195ba948694a1a541a93196ba91a3a193a9b1a931)) = box29713_4_gram2_run0 := by decide +kernel

private theorem box29713_4_gram2_run : box29713_4_gram1_left.bind (run row29713Orientation.signs 12 0x5491945195ba948694a1a541a93196ba91a3a193a9b1a931) = box29713_4_gram2_run0 :=
  box29713_4_gram2_run0_eq

def box29713_4_gram2 : Tree 12 := .close 12 0x5491945195ba948694a1a541a93196ba91a3a193a9b1a931
private theorem box29713_4_gram2_checked : box29713_4_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box29713_4_gram2_run (by decide +kernel)

private def box29713_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram1_right.bind (run row29713Orientation.signs 10 0xb186816486b1b891645161b8b186b6a561a5a541))).map Grid.toRows)
private def box29713_4_gram3_run0 : Option (Grid 12) := box29713_4_gram3_run0Rows.map Grid.ofRows
private theorem box29713_4_gram3_run0_eq : (box29713_4_gram1_right.bind (run row29713Orientation.signs 10 0xb186816486b1b891645161b8b186b6a561a5a541)) = box29713_4_gram3_run0 := by decide +kernel

private theorem box29713_4_gram3_run : box29713_4_gram1_right.bind (run row29713Orientation.signs 10 0xb186816486b1b891645161b8b186b6a561a5a541) = box29713_4_gram3_run0 :=
  box29713_4_gram3_run0_eq

def box29713_4_gram3 : Tree 12 := .close 10 0xb186816486b1b891645161b8b186b6a561a5a541
private theorem box29713_4_gram3_checked : box29713_4_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram3_run (by decide +kernel)

def box29713_4_gram1 : Tree 12 := .split 1 0xa153 1 10 (85186820368698) box29713_4_gram2 box29713_4_gram3
private theorem box29713_4_gram1_checked : box29713_4_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_4_gram1_run box29713_4_gram1_left_eq box29713_4_gram1_right_eq box29713_4_gram2_checked box29713_4_gram3_checked

private theorem box29713_4_gram4_run : box29713_4_gram0_right.bind (run row29713Orientation.signs 0 0x0) = box29713_4_gram0_right :=
  run_from_zero row29713Orientation.signs 0 box29713_4_gram0_right

private def box29713_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram0_right 0 0 1 10 (104134017518856) false).map Grid.toRows)
private def box29713_4_gram4_left : Option (Grid 12) := box29713_4_gram4_leftRows.map Grid.ofRows
private theorem box29713_4_gram4_left_eq : splitChild? row29713Orientation.signs box29713_4_gram0_right 0 0 1 10 (104134017518856) false = box29713_4_gram4_left := by decide +kernel

private def box29713_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram0_right 0 0 1 10 (104134017518856) true).map Grid.toRows)
private def box29713_4_gram4_right : Option (Grid 12) := box29713_4_gram4_rightRows.map Grid.ofRows
private theorem box29713_4_gram4_right_eq : splitChild? row29713Orientation.signs box29713_4_gram0_right 0 0 1 10 (104134017518856) true = box29713_4_gram4_right := by decide +kernel

private def box29713_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram4_left.bind (run row29713Orientation.signs 10 0xa193a8b140a1a8b991a3a193a9b187b1a93171a0))).map Grid.toRows)
private def box29713_4_gram5_run0 : Option (Grid 12) := box29713_4_gram5_run0Rows.map Grid.ofRows
private theorem box29713_4_gram5_run0_eq : (box29713_4_gram4_left.bind (run row29713Orientation.signs 10 0xa193a8b140a1a8b991a3a193a9b187b1a93171a0)) = box29713_4_gram5_run0 := by decide +kernel

private theorem box29713_4_gram5_run : box29713_4_gram4_left.bind (run row29713Orientation.signs 10 0xa193a8b140a1a8b991a3a193a9b187b1a93171a0) = box29713_4_gram5_run0 :=
  box29713_4_gram5_run0_eq

private def box29713_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram5_run0 0 0 5 10 (-65203623471986) false).map Grid.toRows)
private def box29713_4_gram5_left : Option (Grid 12) := box29713_4_gram5_leftRows.map Grid.ofRows
private theorem box29713_4_gram5_left_eq : splitChild? row29713Orientation.signs box29713_4_gram5_run0 0 0 5 10 (-65203623471986) false = box29713_4_gram5_left := by decide +kernel

private def box29713_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram5_run0 0 0 5 10 (-65203623471986) true).map Grid.toRows)
private def box29713_4_gram5_right : Option (Grid 12) := box29713_4_gram5_rightRows.map Grid.ofRows
private theorem box29713_4_gram5_right_eq : splitChild? row29713Orientation.signs box29713_4_gram5_run0 0 0 5 10 (-65203623471986) true = box29713_4_gram5_right := by decide +kernel

private def box29713_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram5_left.bind (run row29713Orientation.signs 3 0x76b5b6a595a3))).map Grid.toRows)
private def box29713_4_gram6_run0 : Option (Grid 12) := box29713_4_gram6_run0Rows.map Grid.ofRows
private theorem box29713_4_gram6_run0_eq : (box29713_4_gram5_left.bind (run row29713Orientation.signs 3 0x76b5b6a595a3)) = box29713_4_gram6_run0 := by decide +kernel

private theorem box29713_4_gram6_run : box29713_4_gram5_left.bind (run row29713Orientation.signs 3 0x76b5b6a595a3) = box29713_4_gram6_run0 :=
  box29713_4_gram6_run0_eq

private def box29713_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram6_run0 0 0 1 10 (73349166705491) false).map Grid.toRows)
private def box29713_4_gram6_left : Option (Grid 12) := box29713_4_gram6_leftRows.map Grid.ofRows
private theorem box29713_4_gram6_left_eq : splitChild? row29713Orientation.signs box29713_4_gram6_run0 0 0 1 10 (73349166705491) false = box29713_4_gram6_left := by decide +kernel

private def box29713_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram6_run0 0 0 1 10 (73349166705491) true).map Grid.toRows)
private def box29713_4_gram6_right : Option (Grid 12) := box29713_4_gram6_rightRows.map Grid.ofRows
private theorem box29713_4_gram6_right_eq : splitChild? row29713Orientation.signs box29713_4_gram6_run0 0 0 1 10 (73349166705491) true = box29713_4_gram6_right := by decide +kernel

private def box29713_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram6_left.bind (run row29713Orientation.signs 7 0xa19881a4a874a193a9b1a8b1a451))).map Grid.toRows)
private def box29713_4_gram7_run0 : Option (Grid 12) := box29713_4_gram7_run0Rows.map Grid.ofRows
private theorem box29713_4_gram7_run0_eq : (box29713_4_gram6_left.bind (run row29713Orientation.signs 7 0xa19881a4a874a193a9b1a8b1a451)) = box29713_4_gram7_run0 := by decide +kernel

private theorem box29713_4_gram7_run : box29713_4_gram6_left.bind (run row29713Orientation.signs 7 0xa19881a4a874a193a9b1a8b1a451) = box29713_4_gram7_run0 :=
  box29713_4_gram7_run0_eq

def box29713_4_gram7 : Tree 12 := .close 7 0xa19881a4a874a193a9b1a8b1a451
private theorem box29713_4_gram7_checked : box29713_4_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box29713_4_gram7_run (by decide +kernel)

private def box29713_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram6_right.bind (run row29713Orientation.signs 17 0x8594a8b195b79784a87487b194a1a470948640a1968171a0a47096ba61a5a931a031))).map Grid.toRows)
private def box29713_4_gram8_run0 : Option (Grid 12) := box29713_4_gram8_run0Rows.map Grid.ofRows
private theorem box29713_4_gram8_run0_eq : (box29713_4_gram6_right.bind (run row29713Orientation.signs 17 0x8594a8b195b79784a87487b194a1a470948640a1968171a0a47096ba61a5a931a031)) = box29713_4_gram8_run0 := by decide +kernel

private theorem box29713_4_gram8_run : box29713_4_gram6_right.bind (run row29713Orientation.signs 17 0x8594a8b195b79784a87487b194a1a470948640a1968171a0a47096ba61a5a931a031) = box29713_4_gram8_run0 :=
  box29713_4_gram8_run0_eq

private def box29713_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram8_run0 0 0 5 10 (-82752720372948) false).map Grid.toRows)
private def box29713_4_gram8_left : Option (Grid 12) := box29713_4_gram8_leftRows.map Grid.ofRows
private theorem box29713_4_gram8_left_eq : splitChild? row29713Orientation.signs box29713_4_gram8_run0 0 0 5 10 (-82752720372948) false = box29713_4_gram8_left := by decide +kernel

private def box29713_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram8_run0 0 0 5 10 (-82752720372948) true).map Grid.toRows)
private def box29713_4_gram8_right : Option (Grid 12) := box29713_4_gram8_rightRows.map Grid.ofRows
private theorem box29713_4_gram8_right_eq : splitChild? row29713Orientation.signs box29713_4_gram8_run0 0 0 5 10 (-82752720372948) true = box29713_4_gram8_right := by decide +kernel

private def box29713_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram8_left.bind (run row29713Orientation.signs 15 0x70647682876287b186b1b891b1658154b86161b8b8a685a6b186b6a561a5))).map Grid.toRows)
private def box29713_4_gram9_run0 : Option (Grid 12) := box29713_4_gram9_run0Rows.map Grid.ofRows
private theorem box29713_4_gram9_run0_eq : (box29713_4_gram8_left.bind (run row29713Orientation.signs 15 0x70647682876287b186b1b891b1658154b86161b8b8a685a6b186b6a561a5)) = box29713_4_gram9_run0 := by decide +kernel

private theorem box29713_4_gram9_run : box29713_4_gram8_left.bind (run row29713Orientation.signs 15 0x70647682876287b186b1b891b1658154b86161b8b8a685a6b186b6a561a5) = box29713_4_gram9_run0 :=
  box29713_4_gram9_run0_eq

def box29713_4_gram9 : Tree 12 := .close 15 0x70647682876287b186b1b891b1658154b86161b8b8a685a6b186b6a561a5
private theorem box29713_4_gram9_checked : box29713_4_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box29713_4_gram9_run (by decide +kernel)

private def box29713_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram8_right.bind (run row29713Orientation.signs 8 0xb198b8a6b6a5b1a581a4a874a154a451))).map Grid.toRows)
private def box29713_4_gram10_run0 : Option (Grid 12) := box29713_4_gram10_run0Rows.map Grid.ofRows
private theorem box29713_4_gram10_run0_eq : (box29713_4_gram8_right.bind (run row29713Orientation.signs 8 0xb198b8a6b6a5b1a581a4a874a154a451)) = box29713_4_gram10_run0 := by decide +kernel

private theorem box29713_4_gram10_run : box29713_4_gram8_right.bind (run row29713Orientation.signs 8 0xb198b8a6b6a5b1a581a4a874a154a451) = box29713_4_gram10_run0 :=
  box29713_4_gram10_run0_eq

def box29713_4_gram10 : Tree 12 := .close 8 0xb198b8a6b6a5b1a581a4a874a154a451
private theorem box29713_4_gram10_checked : box29713_4_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram10_run (by decide +kernel)

def box29713_4_gram8 : Tree 12 := .split 17 0x8594a8b195b79784a87487b194a1a470948640a1968171a0a47096ba61a5a931a031 5 10 (-82752720372948) box29713_4_gram9 box29713_4_gram10
private theorem box29713_4_gram8_checked : box29713_4_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box29713_4_gram8_run box29713_4_gram8_left_eq box29713_4_gram8_right_eq box29713_4_gram9_checked box29713_4_gram10_checked

def box29713_4_gram6 : Tree 12 := .split 3 0x76b5b6a595a3 1 10 (73349166705491) box29713_4_gram7 box29713_4_gram8
private theorem box29713_4_gram6_checked : box29713_4_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box29713_4_gram6_run box29713_4_gram6_left_eq box29713_4_gram6_right_eq box29713_4_gram7_checked box29713_4_gram8_checked

private def box29713_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram5_right.bind (run row29713Orientation.signs 8 0xa6b8a8b6b8a6b6a5a874a451a541a470))).map Grid.toRows)
private def box29713_4_gram11_run0 : Option (Grid 12) := box29713_4_gram11_run0Rows.map Grid.ofRows
private theorem box29713_4_gram11_run0_eq : (box29713_4_gram5_right.bind (run row29713Orientation.signs 8 0xa6b8a8b6b8a6b6a5a874a451a541a470)) = box29713_4_gram11_run0 := by decide +kernel

private theorem box29713_4_gram11_run : box29713_4_gram5_right.bind (run row29713Orientation.signs 8 0xa6b8a8b6b8a6b6a5a874a451a541a470) = box29713_4_gram11_run0 :=
  box29713_4_gram11_run0_eq

def box29713_4_gram11 : Tree 12 := .close 8 0xa6b8a8b6b8a6b6a5a874a451a541a470
private theorem box29713_4_gram11_checked : box29713_4_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram11_run (by decide +kernel)

def box29713_4_gram5 : Tree 12 := .split 10 0xa193a8b140a1a8b991a3a193a9b187b1a93171a0 5 10 (-65203623471986) box29713_4_gram6 box29713_4_gram11
private theorem box29713_4_gram5_checked : box29713_4_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_4_gram5_run box29713_4_gram5_left_eq box29713_4_gram5_right_eq box29713_4_gram6_checked box29713_4_gram11_checked

private def box29713_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1))).map Grid.toRows)
private def box29713_4_gram12_run0 : Option (Grid 12) := box29713_4_gram12_run0Rows.map Grid.ofRows
private theorem box29713_4_gram12_run0_eq : (box29713_4_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1)) = box29713_4_gram12_run0 := by decide +kernel

private theorem box29713_4_gram12_run : box29713_4_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1) = box29713_4_gram12_run0 :=
  box29713_4_gram12_run0_eq

private def box29713_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram12_run0 0 0 5 10 (-59103378600910) false).map Grid.toRows)
private def box29713_4_gram12_left : Option (Grid 12) := box29713_4_gram12_leftRows.map Grid.ofRows
private theorem box29713_4_gram12_left_eq : splitChild? row29713Orientation.signs box29713_4_gram12_run0 0 0 5 10 (-59103378600910) false = box29713_4_gram12_left := by decide +kernel

private def box29713_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram12_run0 0 0 5 10 (-59103378600910) true).map Grid.toRows)
private def box29713_4_gram12_right : Option (Grid 12) := box29713_4_gram12_rightRows.map Grid.ofRows
private theorem box29713_4_gram12_right_eq : splitChild? row29713Orientation.signs box29713_4_gram12_run0 0 0 5 10 (-59103378600910) true = box29713_4_gram12_right := by decide +kernel

private def box29713_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram12_left.bind (run row29713Orientation.signs 4 0xa8b961b8b86161a5))).map Grid.toRows)
private def box29713_4_gram13_run0 : Option (Grid 12) := box29713_4_gram13_run0Rows.map Grid.ofRows
private theorem box29713_4_gram13_run0_eq : (box29713_4_gram12_left.bind (run row29713Orientation.signs 4 0xa8b961b8b86161a5)) = box29713_4_gram13_run0 := by decide +kernel

private theorem box29713_4_gram13_run : box29713_4_gram12_left.bind (run row29713Orientation.signs 4 0xa8b961b8b86161a5) = box29713_4_gram13_run0 :=
  box29713_4_gram13_run0_eq

private def box29713_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram13_run0 0 0 1 10 (142875271954969) false).map Grid.toRows)
private def box29713_4_gram13_left : Option (Grid 12) := box29713_4_gram13_leftRows.map Grid.ofRows
private theorem box29713_4_gram13_left_eq : splitChild? row29713Orientation.signs box29713_4_gram13_run0 0 0 1 10 (142875271954969) false = box29713_4_gram13_left := by decide +kernel

private def box29713_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram13_run0 0 0 1 10 (142875271954969) true).map Grid.toRows)
private def box29713_4_gram13_right : Option (Grid 12) := box29713_4_gram13_rightRows.map Grid.ofRows
private theorem box29713_4_gram13_right_eq : splitChild? row29713Orientation.signs box29713_4_gram13_run0 0 0 1 10 (142875271954969) true = box29713_4_gram13_right := by decide +kernel

private def box29713_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram13_left.bind (run row29713Orientation.signs 2 0xa470a031))).map Grid.toRows)
private def box29713_4_gram14_run0 : Option (Grid 12) := box29713_4_gram14_run0Rows.map Grid.ofRows
private theorem box29713_4_gram14_run0_eq : (box29713_4_gram13_left.bind (run row29713Orientation.signs 2 0xa470a031)) = box29713_4_gram14_run0 := by decide +kernel

private theorem box29713_4_gram14_run : box29713_4_gram13_left.bind (run row29713Orientation.signs 2 0xa470a031) = box29713_4_gram14_run0 :=
  box29713_4_gram14_run0_eq

private def box29713_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram14_run0 0 0 5 10 (-79702597937410) false).map Grid.toRows)
private def box29713_4_gram14_left : Option (Grid 12) := box29713_4_gram14_leftRows.map Grid.ofRows
private theorem box29713_4_gram14_left_eq : splitChild? row29713Orientation.signs box29713_4_gram14_run0 0 0 5 10 (-79702597937410) false = box29713_4_gram14_left := by decide +kernel

private def box29713_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_4_gram14_run0 0 0 5 10 (-79702597937410) true).map Grid.toRows)
private def box29713_4_gram14_right : Option (Grid 12) := box29713_4_gram14_rightRows.map Grid.ofRows
private theorem box29713_4_gram14_right_eq : splitChild? row29713Orientation.signs box29713_4_gram14_run0 0 0 5 10 (-79702597937410) true = box29713_4_gram14_right := by decide +kernel

private def box29713_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram14_left.bind (run row29713Orientation.signs 5 0x86b1b891b186b6a561a5))).map Grid.toRows)
private def box29713_4_gram15_run0 : Option (Grid 12) := box29713_4_gram15_run0Rows.map Grid.ofRows
private theorem box29713_4_gram15_run0_eq : (box29713_4_gram14_left.bind (run row29713Orientation.signs 5 0x86b1b891b186b6a561a5)) = box29713_4_gram15_run0 := by decide +kernel

private theorem box29713_4_gram15_run : box29713_4_gram14_left.bind (run row29713Orientation.signs 5 0x86b1b891b186b6a561a5) = box29713_4_gram15_run0 :=
  box29713_4_gram15_run0_eq

def box29713_4_gram15 : Tree 12 := .close 5 0x86b1b891b186b6a561a5
private theorem box29713_4_gram15_checked : box29713_4_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box29713_4_gram15_run (by decide +kernel)

private def box29713_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram14_right.bind (run row29713Orientation.signs 32 0x8651854181b961b8b8a6b186a874815485638753854386b143a1b8915341a831a43183964396948673a5b1658563946396b186b143a1a43161b843969486b16596b1b89161b8b1659681b861b6a561a5))).map Grid.toRows)
private def box29713_4_gram16_run0 : Option (Grid 12) := box29713_4_gram16_run0Rows.map Grid.ofRows
private theorem box29713_4_gram16_run0_eq : (box29713_4_gram14_right.bind (run row29713Orientation.signs 32 0x8651854181b961b8b8a6b186a874815485638753854386b143a1b8915341a831a43183964396948673a5b1658563946396b186b143a1a43161b843969486b16596b1b89161b8b1659681b861b6a561a5)) = box29713_4_gram16_run0 := by decide +kernel

private def box29713_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram16_run0.bind (run row29713Orientation.signs 8 0x8651854181b961b8b8a6b186a8748154))).map Grid.toRows)
private def box29713_4_gram16_run32 : Option (Grid 12) := box29713_4_gram16_run32Rows.map Grid.ofRows
private theorem box29713_4_gram16_run32_eq : (box29713_4_gram16_run0.bind (run row29713Orientation.signs 8 0x8651854181b961b8b8a6b186a8748154)) = box29713_4_gram16_run32 := by decide +kernel

private theorem box29713_4_gram16_run : box29713_4_gram14_right.bind (run row29713Orientation.signs 40 0x8651854181b961b8b8a6b186a874815485638753854386b143a1b8915341a831a43183964396948673a5b1658563946396b186b143a1a43161b843969486b16596b1b89161b8b1659681b861b6a561a5) = box29713_4_gram16_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0x8651854181b961b8b8a6b186a874815485638753854386b143a1b8915341a831a43183964396948673a5b1658563946396b186b143a1a43161b843969486b16596b1b89161b8b1659681b861b6a561a5 box29713_4_gram16_run0_eq (box29713_4_gram16_run32_eq)

def box29713_4_gram16 : Tree 12 := .close 40 0x8651854181b961b8b8a6b186a874815485638753854386b143a1b8915341a831a43183964396948673a5b1658563946396b186b143a1a43161b843969486b16596b1b89161b8b1659681b861b6a561a5
private theorem box29713_4_gram16_checked : box29713_4_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram16_run (by decide +kernel)

def box29713_4_gram14 : Tree 12 := .split 2 0xa470a031 5 10 (-79702597937410) box29713_4_gram15 box29713_4_gram16
private theorem box29713_4_gram14_checked : box29713_4_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box29713_4_gram14_run box29713_4_gram14_left_eq box29713_4_gram14_right_eq box29713_4_gram15_checked box29713_4_gram16_checked

private def box29713_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram13_right.bind (run row29713Orientation.signs 1 0x65a1))).map Grid.toRows)
private def box29713_4_gram17_run0 : Option (Grid 12) := box29713_4_gram17_run0Rows.map Grid.ofRows
private theorem box29713_4_gram17_run0_eq : (box29713_4_gram13_right.bind (run row29713Orientation.signs 1 0x65a1)) = box29713_4_gram17_run0 := by decide +kernel

private theorem box29713_4_gram17_run : box29713_4_gram13_right.bind (run row29713Orientation.signs 1 0x65a1) = box29713_4_gram17_run0 :=
  box29713_4_gram17_run0_eq

def box29713_4_gram17 : Tree 12 := .close 1 0x65a1
private theorem box29713_4_gram17_checked : box29713_4_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram17_run (by decide +kernel)

def box29713_4_gram13 : Tree 12 := .split 4 0xa8b961b8b86161a5 1 10 (142875271954969) box29713_4_gram14 box29713_4_gram17
private theorem box29713_4_gram13_checked : box29713_4_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box29713_4_gram13_run box29713_4_gram13_left_eq box29713_4_gram13_right_eq box29713_4_gram14_checked box29713_4_gram17_checked

private def box29713_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_4_gram12_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_4_gram18_run0 : Option (Grid 12) := box29713_4_gram18_run0Rows.map Grid.ofRows
private theorem box29713_4_gram18_run0_eq : (box29713_4_gram12_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_4_gram18_run0 := by decide +kernel

private theorem box29713_4_gram18_run : box29713_4_gram12_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_4_gram18_run0 :=
  box29713_4_gram18_run0_eq

def box29713_4_gram18 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_4_gram18_checked : box29713_4_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box29713_4_gram18_run (by decide +kernel)

def box29713_4_gram12 : Tree 12 := .split 2 0x96baa9b1 5 10 (-59103378600910) box29713_4_gram13 box29713_4_gram18
private theorem box29713_4_gram12_checked : box29713_4_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box29713_4_gram12_run box29713_4_gram12_left_eq box29713_4_gram12_right_eq box29713_4_gram13_checked box29713_4_gram18_checked

def box29713_4_gram4 : Tree 12 := .split 0 0x0 1 10 (104134017518856) box29713_4_gram5 box29713_4_gram12
private theorem box29713_4_gram4_checked : box29713_4_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_4_gram4_run box29713_4_gram4_left_eq box29713_4_gram4_right_eq box29713_4_gram5_checked box29713_4_gram12_checked

def box29713_4_gram0 : Tree 12 := .split 4 0xb6819653b891a470 5 10 (-100301817273910) box29713_4_gram1 box29713_4_gram4
private theorem box29713_4_gram0_checked : box29713_4_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_4_start = true :=
  Tree.checkToFrom_split_eq box29713_4_gram0_run box29713_4_gram0_left_eq box29713_4_gram0_right_eq box29713_4_gram1_checked box29713_4_gram4_checked

def box29713_4 : CoherenceTree 12 := .box box29713_4_gram0

theorem box29713_4_checked : box29713_4.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29713_4_gram0)
    box29713_4_start_eq box29713_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
