module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_15_gram333_run : box27034_15_gram255_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram255_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram255_right

private def box27034_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram255_right 0 0 0 11 (70647831499352) false).map Grid.toRows)
private def box27034_15_gram333_left : Option (Grid 12) := box27034_15_gram333_leftRows.map Grid.ofRows
private theorem box27034_15_gram333_left_eq : splitChild? row27034Orientation.signs box27034_15_gram255_right 0 0 0 11 (70647831499352) false = box27034_15_gram333_left := by decide +kernel

private def box27034_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram255_right 0 0 0 11 (70647831499352) true).map Grid.toRows)
private def box27034_15_gram333_right : Option (Grid 12) := box27034_15_gram333_rightRows.map Grid.ofRows
private theorem box27034_15_gram333_right_eq : splitChild? row27034Orientation.signs box27034_15_gram255_right 0 0 0 11 (70647831499352) true = box27034_15_gram333_right := by decide +kernel

private theorem box27034_15_gram334_run : box27034_15_gram333_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram333_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram333_left

private def box27034_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram333_left 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram334_left : Option (Grid 12) := box27034_15_gram334_leftRows.map Grid.ofRows
private theorem box27034_15_gram334_left_eq : splitChild? row27034Orientation.signs box27034_15_gram333_left 0 0 0 6 (164743236225479) false = box27034_15_gram334_left := by decide +kernel

private def box27034_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram333_left 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram334_right : Option (Grid 12) := box27034_15_gram334_rightRows.map Grid.ofRows
private theorem box27034_15_gram334_right_eq : splitChild? row27034Orientation.signs box27034_15_gram333_left 0 0 0 6 (164743236225479) true = box27034_15_gram334_right := by decide +kernel

private def box27034_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram334_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram335_run0 : Option (Grid 12) := box27034_15_gram335_run0Rows.map Grid.ofRows
private theorem box27034_15_gram335_run0_eq : (box27034_15_gram334_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram335_run0 := by decide +kernel

private theorem box27034_15_gram335_run : box27034_15_gram334_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram335_run0 :=
  box27034_15_gram335_run0_eq

private def box27034_15_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram335_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram335_left : Option (Grid 12) := box27034_15_gram335_leftRows.map Grid.ofRows
private theorem box27034_15_gram335_left_eq : splitChild? row27034Orientation.signs box27034_15_gram335_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram335_left := by decide +kernel

private def box27034_15_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram335_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram335_right : Option (Grid 12) := box27034_15_gram335_rightRows.map Grid.ofRows
private theorem box27034_15_gram335_right_eq : splitChild? row27034Orientation.signs box27034_15_gram335_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram335_right := by decide +kernel

private def box27034_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram335_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram336_run0 : Option (Grid 12) := box27034_15_gram336_run0Rows.map Grid.ofRows
private theorem box27034_15_gram336_run0_eq : (box27034_15_gram335_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram336_run0 := by decide +kernel

private theorem box27034_15_gram336_run : box27034_15_gram335_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram336_run0 :=
  box27034_15_gram336_run0_eq

private def box27034_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram336_run0 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram336_left : Option (Grid 12) := box27034_15_gram336_leftRows.map Grid.ofRows
private theorem box27034_15_gram336_left_eq : splitChild? row27034Orientation.signs box27034_15_gram336_run0 0 0 0 11 (47472660474338) false = box27034_15_gram336_left := by decide +kernel

private def box27034_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram336_run0 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram336_right : Option (Grid 12) := box27034_15_gram336_rightRows.map Grid.ofRows
private theorem box27034_15_gram336_right_eq : splitChild? row27034Orientation.signs box27034_15_gram336_run0 0 0 0 11 (47472660474338) true = box27034_15_gram336_right := by decide +kernel

private def box27034_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram336_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram337_run0 : Option (Grid 12) := box27034_15_gram337_run0Rows.map Grid.ofRows
private theorem box27034_15_gram337_run0_eq : (box27034_15_gram336_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram337_run0 := by decide +kernel

private theorem box27034_15_gram337_run : box27034_15_gram336_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram337_run0 :=
  box27034_15_gram337_run0_eq

private def box27034_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram337_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram337_left : Option (Grid 12) := box27034_15_gram337_leftRows.map Grid.ofRows
private theorem box27034_15_gram337_left_eq : splitChild? row27034Orientation.signs box27034_15_gram337_run0 0 0 0 6 (142265425513499) false = box27034_15_gram337_left := by decide +kernel

private def box27034_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram337_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram337_right : Option (Grid 12) := box27034_15_gram337_rightRows.map Grid.ofRows
private theorem box27034_15_gram337_right_eq : splitChild? row27034Orientation.signs box27034_15_gram337_run0 0 0 0 6 (142265425513499) true = box27034_15_gram337_right := by decide +kernel

private def box27034_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram337_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310))).map Grid.toRows)
private def box27034_15_gram338_run0 : Option (Grid 12) := box27034_15_gram338_run0Rows.map Grid.ofRows
private theorem box27034_15_gram338_run0_eq : (box27034_15_gram337_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310)) = box27034_15_gram338_run0 := by decide +kernel

private theorem box27034_15_gram338_run : box27034_15_gram337_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310) = box27034_15_gram338_run0 :=
  box27034_15_gram338_run0_eq

def box27034_15_gram338 : Tree 12 := .close 11 0x429692b3b96332b0b340936442b0b460b26063406310
private theorem box27034_15_gram338_checked : box27034_15_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram337_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram338_run (by decide +kernel)

private def box27034_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram337_right.bind (run row27034Orientation.signs 16 0x6420429692b092b690b6b963906293649264b3406340631042b0b460b2606120))).map Grid.toRows)
private def box27034_15_gram339_run0 : Option (Grid 12) := box27034_15_gram339_run0Rows.map Grid.ofRows
private theorem box27034_15_gram339_run0_eq : (box27034_15_gram337_right.bind (run row27034Orientation.signs 16 0x6420429692b092b690b6b963906293649264b3406340631042b0b460b2606120)) = box27034_15_gram339_run0 := by decide +kernel

private theorem box27034_15_gram339_run : box27034_15_gram337_right.bind (run row27034Orientation.signs 16 0x6420429692b092b690b6b963906293649264b3406340631042b0b460b2606120) = box27034_15_gram339_run0 :=
  box27034_15_gram339_run0_eq

def box27034_15_gram339 : Tree 12 := .close 16 0x6420429692b092b690b6b963906293649264b3406340631042b0b460b2606120
private theorem box27034_15_gram339_checked : box27034_15_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram337_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram339_run (by decide +kernel)

def box27034_15_gram337 : Tree 12 := .split 1 0xb410 0 6 (142265425513499) box27034_15_gram338 box27034_15_gram339
private theorem box27034_15_gram337_checked : box27034_15_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram336_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram337_run box27034_15_gram337_left_eq box27034_15_gram337_right_eq box27034_15_gram338_checked box27034_15_gram339_checked

private def box27034_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram336_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_15_gram340_run0 : Option (Grid 12) := box27034_15_gram340_run0Rows.map Grid.ofRows
private theorem box27034_15_gram340_run0_eq : (box27034_15_gram336_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_15_gram340_run0 := by decide +kernel

private theorem box27034_15_gram340_run : box27034_15_gram336_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_15_gram340_run0 :=
  box27034_15_gram340_run0_eq

private def box27034_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram340_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram340_left : Option (Grid 12) := box27034_15_gram340_leftRows.map Grid.ofRows
private theorem box27034_15_gram340_left_eq : splitChild? row27034Orientation.signs box27034_15_gram340_run0 0 0 0 6 (142265425513499) false = box27034_15_gram340_left := by decide +kernel

private def box27034_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram340_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram340_right : Option (Grid 12) := box27034_15_gram340_rightRows.map Grid.ofRows
private theorem box27034_15_gram340_right_eq : splitChild? row27034Orientation.signs box27034_15_gram340_run0 0 0 0 6 (142265425513499) true = box27034_15_gram340_right := by decide +kernel

private def box27034_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram340_left.bind (run row27034Orientation.signs 18 0x906490b3b9639062b340b420642092b690b64296b9649364926442b0b460b26063406310))).map Grid.toRows)
private def box27034_15_gram341_run0 : Option (Grid 12) := box27034_15_gram341_run0Rows.map Grid.ofRows
private theorem box27034_15_gram341_run0_eq : (box27034_15_gram340_left.bind (run row27034Orientation.signs 18 0x906490b3b9639062b340b420642092b690b64296b9649364926442b0b460b26063406310)) = box27034_15_gram341_run0 := by decide +kernel

private theorem box27034_15_gram341_run : box27034_15_gram340_left.bind (run row27034Orientation.signs 18 0x906490b3b9639062b340b420642092b690b64296b9649364926442b0b460b26063406310) = box27034_15_gram341_run0 :=
  box27034_15_gram341_run0_eq

def box27034_15_gram341 : Tree 12 := .close 18 0x906490b3b9639062b340b420642092b690b64296b9649364926442b0b460b26063406310
private theorem box27034_15_gram341_checked : box27034_15_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram341_run (by decide +kernel)

private def box27034_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram340_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260))).map Grid.toRows)
private def box27034_15_gram342_run0 : Option (Grid 12) := box27034_15_gram342_run0Rows.map Grid.ofRows
private theorem box27034_15_gram342_run0_eq : (box27034_15_gram340_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260)) = box27034_15_gram342_run0 := by decide +kernel

private theorem box27034_15_gram342_run : box27034_15_gram340_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260) = box27034_15_gram342_run0 :=
  box27034_15_gram342_run0_eq

def box27034_15_gram342 : Tree 12 := .close 7 0x624064204296926442b0b460b260
private theorem box27034_15_gram342_checked : box27034_15_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram342_run (by decide +kernel)

def box27034_15_gram340 : Tree 12 := .split 2 0xb430b410 0 6 (142265425513499) box27034_15_gram341 box27034_15_gram342
private theorem box27034_15_gram340_checked : box27034_15_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram336_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram340_run box27034_15_gram340_left_eq box27034_15_gram340_right_eq box27034_15_gram341_checked box27034_15_gram342_checked

def box27034_15_gram336 : Tree 12 := .split 1 0x6140 0 11 (47472660474338) box27034_15_gram337 box27034_15_gram340
private theorem box27034_15_gram336_checked : box27034_15_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram336_run box27034_15_gram336_left_eq box27034_15_gram336_right_eq box27034_15_gram337_checked box27034_15_gram340_checked

private theorem box27034_15_gram343_run : box27034_15_gram335_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram335_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram335_right

private def box27034_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram335_right 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram343_left : Option (Grid 12) := box27034_15_gram343_leftRows.map Grid.ofRows
private theorem box27034_15_gram343_left_eq : splitChild? row27034Orientation.signs box27034_15_gram335_right 0 0 0 11 (47472660474338) false = box27034_15_gram343_left := by decide +kernel

private def box27034_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram335_right 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram343_right : Option (Grid 12) := box27034_15_gram343_rightRows.map Grid.ofRows
private theorem box27034_15_gram343_right_eq : splitChild? row27034Orientation.signs box27034_15_gram335_right 0 0 0 11 (47472660474338) true = box27034_15_gram343_right := by decide +kernel

private def box27034_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram343_left.bind (run row27034Orientation.signs 3 0xb260b430b410))).map Grid.toRows)
private def box27034_15_gram344_run0 : Option (Grid 12) := box27034_15_gram344_run0Rows.map Grid.ofRows
private theorem box27034_15_gram344_run0_eq : (box27034_15_gram343_left.bind (run row27034Orientation.signs 3 0xb260b430b410)) = box27034_15_gram344_run0 := by decide +kernel

private theorem box27034_15_gram344_run : box27034_15_gram343_left.bind (run row27034Orientation.signs 3 0xb260b430b410) = box27034_15_gram344_run0 :=
  box27034_15_gram344_run0_eq

private def box27034_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram344_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram344_left : Option (Grid 12) := box27034_15_gram344_leftRows.map Grid.ofRows
private theorem box27034_15_gram344_left_eq : splitChild? row27034Orientation.signs box27034_15_gram344_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram344_left := by decide +kernel

private def box27034_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram344_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram344_right : Option (Grid 12) := box27034_15_gram344_rightRows.map Grid.ofRows
private theorem box27034_15_gram344_right_eq : splitChild? row27034Orientation.signs box27034_15_gram344_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram344_right := by decide +kernel

private def box27034_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram344_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_15_gram345_run0 : Option (Grid 12) := box27034_15_gram345_run0Rows.map Grid.ofRows
private theorem box27034_15_gram345_run0_eq : (box27034_15_gram344_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_15_gram345_run0 := by decide +kernel

private theorem box27034_15_gram345_run : box27034_15_gram344_left.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_15_gram345_run0 :=
  box27034_15_gram345_run0_eq

def box27034_15_gram345 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_15_gram345_checked : box27034_15_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram344_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram345_run (by decide +kernel)

private theorem box27034_15_gram346_run : box27034_15_gram344_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram344_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram344_right

private def box27034_15_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram344_right 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram346_left : Option (Grid 12) := box27034_15_gram346_leftRows.map Grid.ofRows
private theorem box27034_15_gram346_left_eq : splitChild? row27034Orientation.signs box27034_15_gram344_right 0 0 0 6 (142265425513499) false = box27034_15_gram346_left := by decide +kernel

private def box27034_15_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram344_right 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram346_right : Option (Grid 12) := box27034_15_gram346_rightRows.map Grid.ofRows
private theorem box27034_15_gram346_right_eq : splitChild? row27034Orientation.signs box27034_15_gram344_right 0 0 0 6 (142265425513499) true = box27034_15_gram346_right := by decide +kernel

private def box27034_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram346_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460))).map Grid.toRows)
private def box27034_15_gram347_run0 : Option (Grid 12) := box27034_15_gram347_run0Rows.map Grid.ofRows
private theorem box27034_15_gram347_run0_eq : (box27034_15_gram346_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460)) = box27034_15_gram347_run0 := by decide +kernel

private theorem box27034_15_gram347_run : box27034_15_gram346_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460) = box27034_15_gram347_run0 :=
  box27034_15_gram347_run0_eq

def box27034_15_gram347 : Tree 12 := .close 4 0xb051b14050b4b460
private theorem box27034_15_gram347_checked : box27034_15_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram346_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram347_run (by decide +kernel)

private def box27034_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram346_right.bind (run row27034Orientation.signs 18 0x934193409140914390439362906232b0b340634063109364926442b0b460b26063406120))).map Grid.toRows)
private def box27034_15_gram348_run0 : Option (Grid 12) := box27034_15_gram348_run0Rows.map Grid.ofRows
private theorem box27034_15_gram348_run0_eq : (box27034_15_gram346_right.bind (run row27034Orientation.signs 18 0x934193409140914390439362906232b0b340634063109364926442b0b460b26063406120)) = box27034_15_gram348_run0 := by decide +kernel

private theorem box27034_15_gram348_run : box27034_15_gram346_right.bind (run row27034Orientation.signs 18 0x934193409140914390439362906232b0b340634063109364926442b0b460b26063406120) = box27034_15_gram348_run0 :=
  box27034_15_gram348_run0_eq

def box27034_15_gram348 : Tree 12 := .close 18 0x934193409140914390439362906232b0b340634063109364926442b0b460b26063406120
private theorem box27034_15_gram348_checked : box27034_15_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram348_run (by decide +kernel)

def box27034_15_gram346 : Tree 12 := .split 0 0x0 0 6 (142265425513499) box27034_15_gram347 box27034_15_gram348
private theorem box27034_15_gram346_checked : box27034_15_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram346_run box27034_15_gram346_left_eq box27034_15_gram346_right_eq box27034_15_gram347_checked box27034_15_gram348_checked

def box27034_15_gram344 : Tree 12 := .split 3 0xb260b430b410 4 6 (-52354182665582) box27034_15_gram345 box27034_15_gram346
private theorem box27034_15_gram344_checked : box27034_15_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram344_run box27034_15_gram344_left_eq box27034_15_gram344_right_eq box27034_15_gram345_checked box27034_15_gram346_checked

private def box27034_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram343_right.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_15_gram349_run0 : Option (Grid 12) := box27034_15_gram349_run0Rows.map Grid.ofRows
private theorem box27034_15_gram349_run0_eq : (box27034_15_gram343_right.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310)) = box27034_15_gram349_run0 := by decide +kernel

private theorem box27034_15_gram349_run : box27034_15_gram343_right.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310) = box27034_15_gram349_run0 :=
  box27034_15_gram349_run0_eq

private def box27034_15_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram349_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram349_left : Option (Grid 12) := box27034_15_gram349_leftRows.map Grid.ofRows
private theorem box27034_15_gram349_left_eq : splitChild? row27034Orientation.signs box27034_15_gram349_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram349_left := by decide +kernel

private def box27034_15_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram349_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram349_right : Option (Grid 12) := box27034_15_gram349_rightRows.map Grid.ofRows
private theorem box27034_15_gram349_right_eq : splitChild? row27034Orientation.signs box27034_15_gram349_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram349_right := by decide +kernel

private theorem box27034_15_gram350_run : box27034_15_gram349_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram349_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram349_left

private def box27034_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram349_left 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram350_left : Option (Grid 12) := box27034_15_gram350_leftRows.map Grid.ofRows
private theorem box27034_15_gram350_left_eq : splitChild? row27034Orientation.signs box27034_15_gram349_left 0 0 0 6 (142265425513499) false = box27034_15_gram350_left := by decide +kernel

private def box27034_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram349_left 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram350_right : Option (Grid 12) := box27034_15_gram350_rightRows.map Grid.ofRows
private theorem box27034_15_gram350_right_eq : splitChild? row27034Orientation.signs box27034_15_gram349_left 0 0 0 6 (142265425513499) true = box27034_15_gram350_right := by decide +kernel

private def box27034_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram350_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_15_gram351_run0 : Option (Grid 12) := box27034_15_gram351_run0Rows.map Grid.ofRows
private theorem box27034_15_gram351_run0_eq : (box27034_15_gram350_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_15_gram351_run0 := by decide +kernel

private theorem box27034_15_gram351_run : box27034_15_gram350_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_15_gram351_run0 :=
  box27034_15_gram351_run0_eq

def box27034_15_gram351 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_15_gram351_checked : box27034_15_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram350_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram351_run (by decide +kernel)

private def box27034_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram350_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_15_gram352_run0 : Option (Grid 12) := box27034_15_gram352_run0Rows.map Grid.ofRows
private theorem box27034_15_gram352_run0_eq : (box27034_15_gram350_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_15_gram352_run0 := by decide +kernel

private theorem box27034_15_gram352_run : box27034_15_gram350_right.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_15_gram352_run0 :=
  box27034_15_gram352_run0_eq

def box27034_15_gram352 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_15_gram352_checked : box27034_15_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram352_run (by decide +kernel)

def box27034_15_gram350 : Tree 12 := .split 0 0x0 0 6 (142265425513499) box27034_15_gram351 box27034_15_gram352
private theorem box27034_15_gram350_checked : box27034_15_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram349_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram350_run box27034_15_gram350_left_eq box27034_15_gram350_right_eq box27034_15_gram351_checked box27034_15_gram352_checked

private def box27034_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram349_right.bind (run row27034Orientation.signs 13 0x6420429660b4926464b042b0b460b064b4636340631061436340))).map Grid.toRows)
private def box27034_15_gram353_run0 : Option (Grid 12) := box27034_15_gram353_run0Rows.map Grid.ofRows
private theorem box27034_15_gram353_run0_eq : (box27034_15_gram349_right.bind (run row27034Orientation.signs 13 0x6420429660b4926464b042b0b460b064b4636340631061436340)) = box27034_15_gram353_run0 := by decide +kernel

private theorem box27034_15_gram353_run : box27034_15_gram349_right.bind (run row27034Orientation.signs 13 0x6420429660b4926464b042b0b460b064b4636340631061436340) = box27034_15_gram353_run0 :=
  box27034_15_gram353_run0_eq

def box27034_15_gram353 : Tree 12 := .close 13 0x6420429660b4926464b042b0b460b064b4636340631061436340
private theorem box27034_15_gram353_checked : box27034_15_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram353_run (by decide +kernel)

def box27034_15_gram349 : Tree 12 := .split 8 0x6320321021b0b260b430b130b410b310 4 6 (-52354182665582) box27034_15_gram350 box27034_15_gram353
private theorem box27034_15_gram349_checked : box27034_15_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram349_run box27034_15_gram349_left_eq box27034_15_gram349_right_eq box27034_15_gram350_checked box27034_15_gram353_checked

def box27034_15_gram343 : Tree 12 := .split 0 0x0 0 11 (47472660474338) box27034_15_gram344 box27034_15_gram349
private theorem box27034_15_gram343_checked : box27034_15_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram335_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram343_run box27034_15_gram343_left_eq box27034_15_gram343_right_eq box27034_15_gram344_checked box27034_15_gram349_checked

def box27034_15_gram335 : Tree 12 := .split 1 0x6140 4 6 (-74831993377562) box27034_15_gram336 box27034_15_gram343
private theorem box27034_15_gram335_checked : box27034_15_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram334_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram335_run box27034_15_gram335_left_eq box27034_15_gram335_right_eq box27034_15_gram336_checked box27034_15_gram343_checked

private def box27034_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram334_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_15_gram354_run0 : Option (Grid 12) := box27034_15_gram354_run0Rows.map Grid.ofRows
private theorem box27034_15_gram354_run0_eq : (box27034_15_gram334_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_15_gram354_run0 := by decide +kernel

private theorem box27034_15_gram354_run : box27034_15_gram334_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_15_gram354_run0 :=
  box27034_15_gram354_run0_eq

private def box27034_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram354_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram354_left : Option (Grid 12) := box27034_15_gram354_leftRows.map Grid.ofRows
private theorem box27034_15_gram354_left_eq : splitChild? row27034Orientation.signs box27034_15_gram354_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram354_left := by decide +kernel

private def box27034_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram354_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram354_right : Option (Grid 12) := box27034_15_gram354_rightRows.map Grid.ofRows
private theorem box27034_15_gram354_right_eq : splitChild? row27034Orientation.signs box27034_15_gram354_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram354_right := by decide +kernel

private theorem box27034_15_gram355_run : box27034_15_gram354_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram354_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram354_left

private def box27034_15_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram354_left 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram355_left : Option (Grid 12) := box27034_15_gram355_leftRows.map Grid.ofRows
private theorem box27034_15_gram355_left_eq : splitChild? row27034Orientation.signs box27034_15_gram354_left 0 0 0 6 (187221046937459) false = box27034_15_gram355_left := by decide +kernel

private def box27034_15_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram354_left 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram355_right : Option (Grid 12) := box27034_15_gram355_rightRows.map Grid.ofRows
private theorem box27034_15_gram355_right_eq : splitChild? row27034Orientation.signs box27034_15_gram354_left 0 0 0 6 (187221046937459) true = box27034_15_gram355_right := by decide +kernel

private def box27034_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram355_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140))).map Grid.toRows)
private def box27034_15_gram356_run0 : Option (Grid 12) := box27034_15_gram356_run0Rows.map Grid.ofRows
private theorem box27034_15_gram356_run0_eq : (box27034_15_gram355_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140)) = box27034_15_gram356_run0 := by decide +kernel

private theorem box27034_15_gram356_run : box27034_15_gram355_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140) = box27034_15_gram356_run0 :=
  box27034_15_gram356_run0_eq

private def box27034_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram356_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram356_left : Option (Grid 12) := box27034_15_gram356_leftRows.map Grid.ofRows
private theorem box27034_15_gram356_left_eq : splitChild? row27034Orientation.signs box27034_15_gram356_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram356_left := by decide +kernel

private def box27034_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram356_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram356_right : Option (Grid 12) := box27034_15_gram356_rightRows.map Grid.ofRows
private theorem box27034_15_gram356_right_eq : splitChild? row27034Orientation.signs box27034_15_gram356_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram356_right := by decide +kernel

private def box27034_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram356_left.bind (run row27034Orientation.signs 9 0x642042969231321093649164426021606140))).map Grid.toRows)
private def box27034_15_gram357_run0 : Option (Grid 12) := box27034_15_gram357_run0Rows.map Grid.ofRows
private theorem box27034_15_gram357_run0_eq : (box27034_15_gram356_left.bind (run row27034Orientation.signs 9 0x642042969231321093649164426021606140)) = box27034_15_gram357_run0 := by decide +kernel

private theorem box27034_15_gram357_run : box27034_15_gram356_left.bind (run row27034Orientation.signs 9 0x642042969231321093649164426021606140) = box27034_15_gram357_run0 :=
  box27034_15_gram357_run0_eq

def box27034_15_gram357 : Tree 12 := .close 9 0x642042969231321093649164426021606140
private theorem box27034_15_gram357_checked : box27034_15_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram356_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram357_run (by decide +kernel)

private def box27034_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram356_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram358_run0 : Option (Grid 12) := box27034_15_gram358_run0Rows.map Grid.ofRows
private theorem box27034_15_gram358_run0_eq : (box27034_15_gram356_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram358_run0 := by decide +kernel

private theorem box27034_15_gram358_run : box27034_15_gram356_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram358_run0 :=
  box27034_15_gram358_run0_eq

def box27034_15_gram358 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram358_checked : box27034_15_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram358_run (by decide +kernel)

def box27034_15_gram356 : Tree 12 := .split 7 0x42b0b260b4106310421021606140 4 6 (-97309804089542) box27034_15_gram357 box27034_15_gram358
private theorem box27034_15_gram356_checked : box27034_15_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram355_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram356_run box27034_15_gram356_left_eq box27034_15_gram356_right_eq box27034_15_gram357_checked box27034_15_gram358_checked

private def box27034_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram355_right.bind (run row27034Orientation.signs 24 0x429692b3b963b94242b0b460b260b31032109364b062b260216063406140b410631060b2b062b260614060b2b062b260))).map Grid.toRows)
private def box27034_15_gram359_run0 : Option (Grid 12) := box27034_15_gram359_run0Rows.map Grid.ofRows
private theorem box27034_15_gram359_run0_eq : (box27034_15_gram355_right.bind (run row27034Orientation.signs 24 0x429692b3b963b94242b0b460b260b31032109364b062b260216063406140b410631060b2b062b260614060b2b062b260)) = box27034_15_gram359_run0 := by decide +kernel

private theorem box27034_15_gram359_run : box27034_15_gram355_right.bind (run row27034Orientation.signs 24 0x429692b3b963b94242b0b460b260b31032109364b062b260216063406140b410631060b2b062b260614060b2b062b260) = box27034_15_gram359_run0 :=
  box27034_15_gram359_run0_eq

def box27034_15_gram359 : Tree 12 := .close 24 0x429692b3b963b94242b0b460b260b31032109364b062b260216063406140b410631060b2b062b260614060b2b062b260
private theorem box27034_15_gram359_checked : box27034_15_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram355_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram359_run (by decide +kernel)

def box27034_15_gram355 : Tree 12 := .split 0 0x0 0 6 (187221046937459) box27034_15_gram356 box27034_15_gram359
private theorem box27034_15_gram355_checked : box27034_15_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram354_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram355_run box27034_15_gram355_left_eq box27034_15_gram355_right_eq box27034_15_gram356_checked box27034_15_gram359_checked

private def box27034_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram354_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_15_gram360_run0 : Option (Grid 12) := box27034_15_gram360_run0Rows.map Grid.ofRows
private theorem box27034_15_gram360_run0_eq : (box27034_15_gram354_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_15_gram360_run0 := by decide +kernel

private theorem box27034_15_gram360_run : box27034_15_gram354_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_15_gram360_run0 :=
  box27034_15_gram360_run0_eq

private def box27034_15_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram360_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram360_left : Option (Grid 12) := box27034_15_gram360_leftRows.map Grid.ofRows
private theorem box27034_15_gram360_left_eq : splitChild? row27034Orientation.signs box27034_15_gram360_run0 0 0 0 6 (187221046937459) false = box27034_15_gram360_left := by decide +kernel

private def box27034_15_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram360_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram360_right : Option (Grid 12) := box27034_15_gram360_rightRows.map Grid.ofRows
private theorem box27034_15_gram360_right_eq : splitChild? row27034Orientation.signs box27034_15_gram360_run0 0 0 0 6 (187221046937459) true = box27034_15_gram360_right := by decide +kernel

private def box27034_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram360_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_15_gram361_run0 : Option (Grid 12) := box27034_15_gram361_run0Rows.map Grid.ofRows
private theorem box27034_15_gram361_run0_eq : (box27034_15_gram360_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_15_gram361_run0 := by decide +kernel

private theorem box27034_15_gram361_run : box27034_15_gram360_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_15_gram361_run0 :=
  box27034_15_gram361_run0_eq

private def box27034_15_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram361_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram361_left : Option (Grid 12) := box27034_15_gram361_leftRows.map Grid.ofRows
private theorem box27034_15_gram361_left_eq : splitChild? row27034Orientation.signs box27034_15_gram361_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram361_left := by decide +kernel

private def box27034_15_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram361_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram361_right : Option (Grid 12) := box27034_15_gram361_rightRows.map Grid.ofRows
private theorem box27034_15_gram361_right_eq : splitChild? row27034Orientation.signs box27034_15_gram361_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram361_right := by decide +kernel

private def box27034_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_15_gram362_run0 : Option (Grid 12) := box27034_15_gram362_run0Rows.map Grid.ofRows
private theorem box27034_15_gram362_run0_eq : (box27034_15_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_15_gram362_run0 := by decide +kernel

private theorem box27034_15_gram362_run : box27034_15_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_15_gram362_run0 :=
  box27034_15_gram362_run0_eq

def box27034_15_gram362 : Tree 12 := .close 3 0x429692644260
private theorem box27034_15_gram362_checked : box27034_15_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram362_run (by decide +kernel)

private def box27034_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram361_right.bind (run row27034Orientation.signs 5 0x64204296642042964260))).map Grid.toRows)
private def box27034_15_gram363_run0 : Option (Grid 12) := box27034_15_gram363_run0Rows.map Grid.ofRows
private theorem box27034_15_gram363_run0_eq : (box27034_15_gram361_right.bind (run row27034Orientation.signs 5 0x64204296642042964260)) = box27034_15_gram363_run0 := by decide +kernel

private theorem box27034_15_gram363_run : box27034_15_gram361_right.bind (run row27034Orientation.signs 5 0x64204296642042964260) = box27034_15_gram363_run0 :=
  box27034_15_gram363_run0_eq

def box27034_15_gram363 : Tree 12 := .close 5 0x64204296642042964260
private theorem box27034_15_gram363_checked : box27034_15_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram363_run (by decide +kernel)

def box27034_15_gram361 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-52354182665582) box27034_15_gram362 box27034_15_gram363
private theorem box27034_15_gram361_checked : box27034_15_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram360_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram361_run box27034_15_gram361_left_eq box27034_15_gram361_right_eq box27034_15_gram362_checked box27034_15_gram363_checked

private def box27034_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram360_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260))).map Grid.toRows)
private def box27034_15_gram364_run0 : Option (Grid 12) := box27034_15_gram364_run0Rows.map Grid.ofRows
private theorem box27034_15_gram364_run0_eq : (box27034_15_gram360_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260)) = box27034_15_gram364_run0 := by decide +kernel

private theorem box27034_15_gram364_run : box27034_15_gram360_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260) = box27034_15_gram364_run0 :=
  box27034_15_gram364_run0_eq

def box27034_15_gram364 : Tree 12 := .close 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260
private theorem box27034_15_gram364_checked : box27034_15_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram360_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram364_run (by decide +kernel)

def box27034_15_gram360 : Tree 12 := .split 1 0x4296 0 6 (187221046937459) box27034_15_gram361 box27034_15_gram364
private theorem box27034_15_gram360_checked : box27034_15_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram354_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram360_run box27034_15_gram360_left_eq box27034_15_gram360_right_eq box27034_15_gram361_checked box27034_15_gram364_checked

def box27034_15_gram354 : Tree 12 := .split 1 0x6120 4 6 (-74831993377562) box27034_15_gram355 box27034_15_gram360
private theorem box27034_15_gram354_checked : box27034_15_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram334_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram354_run box27034_15_gram354_left_eq box27034_15_gram354_right_eq box27034_15_gram355_checked box27034_15_gram360_checked

def box27034_15_gram334 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27034_15_gram335 box27034_15_gram354
private theorem box27034_15_gram334_checked : box27034_15_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram334_run box27034_15_gram334_left_eq box27034_15_gram334_right_eq box27034_15_gram335_checked box27034_15_gram354_checked

private theorem box27034_15_gram365_run : box27034_15_gram333_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram333_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram333_right

private def box27034_15_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram333_right 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram365_left : Option (Grid 12) := box27034_15_gram365_leftRows.map Grid.ofRows
private theorem box27034_15_gram365_left_eq : splitChild? row27034Orientation.signs box27034_15_gram333_right 0 0 0 6 (164743236225479) false = box27034_15_gram365_left := by decide +kernel

private def box27034_15_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram333_right 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram365_right : Option (Grid 12) := box27034_15_gram365_rightRows.map Grid.ofRows
private theorem box27034_15_gram365_right_eq : splitChild? row27034Orientation.signs box27034_15_gram333_right 0 0 0 6 (164743236225479) true = box27034_15_gram365_right := by decide +kernel

private theorem box27034_15_gram366_run : box27034_15_gram365_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram365_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram365_left

private def box27034_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram365_left 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram366_left : Option (Grid 12) := box27034_15_gram366_leftRows.map Grid.ofRows
private theorem box27034_15_gram366_left_eq : splitChild? row27034Orientation.signs box27034_15_gram365_left 0 0 4 6 (-74831993377562) false = box27034_15_gram366_left := by decide +kernel

private def box27034_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram365_left 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram366_right : Option (Grid 12) := box27034_15_gram366_rightRows.map Grid.ofRows
private theorem box27034_15_gram366_right_eq : splitChild? row27034Orientation.signs box27034_15_gram365_left 0 0 4 6 (-74831993377562) true = box27034_15_gram366_right := by decide +kernel

private def box27034_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram366_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram367_run0 : Option (Grid 12) := box27034_15_gram367_run0Rows.map Grid.ofRows
private theorem box27034_15_gram367_run0_eq : (box27034_15_gram366_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram367_run0 := by decide +kernel

private theorem box27034_15_gram367_run : box27034_15_gram366_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram367_run0 :=
  box27034_15_gram367_run0_eq

private def box27034_15_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram367_run0 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram367_left : Option (Grid 12) := box27034_15_gram367_leftRows.map Grid.ofRows
private theorem box27034_15_gram367_left_eq : splitChild? row27034Orientation.signs box27034_15_gram367_run0 0 0 0 11 (93823002524366) false = box27034_15_gram367_left := by decide +kernel

private def box27034_15_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram367_run0 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram367_right : Option (Grid 12) := box27034_15_gram367_rightRows.map Grid.ofRows
private theorem box27034_15_gram367_right_eq : splitChild? row27034Orientation.signs box27034_15_gram367_run0 0 0 0 11 (93823002524366) true = box27034_15_gram367_right := by decide +kernel

private def box27034_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram367_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_15_gram368_run0 : Option (Grid 12) := box27034_15_gram368_run0Rows.map Grid.ofRows
private theorem box27034_15_gram368_run0_eq : (box27034_15_gram367_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_15_gram368_run0 := by decide +kernel

private theorem box27034_15_gram368_run : box27034_15_gram367_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_15_gram368_run0 :=
  box27034_15_gram368_run0_eq

private def box27034_15_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram368_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram368_left : Option (Grid 12) := box27034_15_gram368_leftRows.map Grid.ofRows
private theorem box27034_15_gram368_left_eq : splitChild? row27034Orientation.signs box27034_15_gram368_run0 0 0 0 6 (142265425513499) false = box27034_15_gram368_left := by decide +kernel

private def box27034_15_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram368_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram368_right : Option (Grid 12) := box27034_15_gram368_rightRows.map Grid.ofRows
private theorem box27034_15_gram368_right_eq : splitChild? row27034Orientation.signs box27034_15_gram368_run0 0 0 0 6 (142265425513499) true = box27034_15_gram368_right := by decide +kernel

private def box27034_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram368_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_15_gram369_run0 : Option (Grid 12) := box27034_15_gram369_run0Rows.map Grid.ofRows
private theorem box27034_15_gram369_run0_eq : (box27034_15_gram368_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_15_gram369_run0 := by decide +kernel

private theorem box27034_15_gram369_run : box27034_15_gram368_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_15_gram369_run0 :=
  box27034_15_gram369_run0_eq

def box27034_15_gram369 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_15_gram369_checked : box27034_15_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram368_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram369_run (by decide +kernel)

private def box27034_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram368_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_15_gram370_run0 : Option (Grid 12) := box27034_15_gram370_run0Rows.map Grid.ofRows
private theorem box27034_15_gram370_run0_eq : (box27034_15_gram368_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120)) = box27034_15_gram370_run0 := by decide +kernel

private theorem box27034_15_gram370_run : box27034_15_gram368_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120) = box27034_15_gram370_run0 :=
  box27034_15_gram370_run0_eq

def box27034_15_gram370 : Tree 12 := .close 10 0x64204296926442b0b460b46363406310b2606120
private theorem box27034_15_gram370_checked : box27034_15_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram368_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram370_run (by decide +kernel)

def box27034_15_gram368 : Tree 12 := .split 2 0xb430b310 0 6 (142265425513499) box27034_15_gram369 box27034_15_gram370
private theorem box27034_15_gram368_checked : box27034_15_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram367_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram368_run box27034_15_gram368_left_eq box27034_15_gram368_right_eq box27034_15_gram369_checked box27034_15_gram370_checked

private def box27034_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram367_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_15_gram371_run0 : Option (Grid 12) := box27034_15_gram371_run0Rows.map Grid.ofRows
private theorem box27034_15_gram371_run0_eq : (box27034_15_gram367_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_15_gram371_run0 := by decide +kernel

private theorem box27034_15_gram371_run : box27034_15_gram367_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_15_gram371_run0 :=
  box27034_15_gram371_run0_eq

private def box27034_15_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram371_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram371_left : Option (Grid 12) := box27034_15_gram371_leftRows.map Grid.ofRows
private theorem box27034_15_gram371_left_eq : splitChild? row27034Orientation.signs box27034_15_gram371_run0 0 0 0 6 (142265425513499) false = box27034_15_gram371_left := by decide +kernel

private def box27034_15_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram371_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram371_right : Option (Grid 12) := box27034_15_gram371_rightRows.map Grid.ofRows
private theorem box27034_15_gram371_right_eq : splitChild? row27034Orientation.signs box27034_15_gram371_run0 0 0 0 6 (142265425513499) true = box27034_15_gram371_right := by decide +kernel

private def box27034_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram371_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram372_run0 : Option (Grid 12) := box27034_15_gram372_run0Rows.map Grid.ofRows
private theorem box27034_15_gram372_run0_eq : (box27034_15_gram371_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram372_run0 := by decide +kernel

private theorem box27034_15_gram372_run : box27034_15_gram371_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram372_run0 :=
  box27034_15_gram372_run0_eq

def box27034_15_gram372 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram372_checked : box27034_15_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram371_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram372_run (by decide +kernel)

private def box27034_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram371_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120))).map Grid.toRows)
private def box27034_15_gram373_run0 : Option (Grid 12) := box27034_15_gram373_run0Rows.map Grid.ofRows
private theorem box27034_15_gram373_run0_eq : (box27034_15_gram371_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120)) = box27034_15_gram373_run0 := by decide +kernel

private theorem box27034_15_gram373_run : box27034_15_gram371_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120) = box27034_15_gram373_run0 :=
  box27034_15_gram373_run0_eq

def box27034_15_gram373 : Tree 12 := .close 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120
private theorem box27034_15_gram373_checked : box27034_15_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram371_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram373_run (by decide +kernel)

def box27034_15_gram371 : Tree 12 := .split 2 0xb430b410 0 6 (142265425513499) box27034_15_gram372 box27034_15_gram373
private theorem box27034_15_gram371_checked : box27034_15_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram371_run box27034_15_gram371_left_eq box27034_15_gram371_right_eq box27034_15_gram372_checked box27034_15_gram373_checked

def box27034_15_gram367 : Tree 12 := .split 1 0x6140 0 11 (93823002524366) box27034_15_gram368 box27034_15_gram371
private theorem box27034_15_gram367_checked : box27034_15_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram366_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram367_run box27034_15_gram367_left_eq box27034_15_gram367_right_eq box27034_15_gram368_checked box27034_15_gram371_checked

private theorem box27034_15_gram374_run : box27034_15_gram366_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram366_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram366_right

private def box27034_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram366_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram374_left : Option (Grid 12) := box27034_15_gram374_leftRows.map Grid.ofRows
private theorem box27034_15_gram374_left_eq : splitChild? row27034Orientation.signs box27034_15_gram366_right 0 0 0 11 (93823002524366) false = box27034_15_gram374_left := by decide +kernel

private def box27034_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram366_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram374_right : Option (Grid 12) := box27034_15_gram374_rightRows.map Grid.ofRows
private theorem box27034_15_gram374_right_eq : splitChild? row27034Orientation.signs box27034_15_gram366_right 0 0 0 11 (93823002524366) true = box27034_15_gram374_right := by decide +kernel

private def box27034_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram374_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_15_gram375_run0 : Option (Grid 12) := box27034_15_gram375_run0Rows.map Grid.ofRows
private theorem box27034_15_gram375_run0_eq : (box27034_15_gram374_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410)) = box27034_15_gram375_run0 := by decide +kernel

private theorem box27034_15_gram375_run : box27034_15_gram374_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410) = box27034_15_gram375_run0 :=
  box27034_15_gram375_run0_eq

private def box27034_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram375_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram375_left : Option (Grid 12) := box27034_15_gram375_leftRows.map Grid.ofRows
private theorem box27034_15_gram375_left_eq : splitChild? row27034Orientation.signs box27034_15_gram375_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram375_left := by decide +kernel

private def box27034_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram375_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram375_right : Option (Grid 12) := box27034_15_gram375_rightRows.map Grid.ofRows
private theorem box27034_15_gram375_right_eq : splitChild? row27034Orientation.signs box27034_15_gram375_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram375_right := by decide +kernel

private def box27034_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram375_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_15_gram376_run0 : Option (Grid 12) := box27034_15_gram376_run0Rows.map Grid.ofRows
private theorem box27034_15_gram376_run0_eq : (box27034_15_gram375_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_15_gram376_run0 := by decide +kernel

private theorem box27034_15_gram376_run : box27034_15_gram375_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_15_gram376_run0 :=
  box27034_15_gram376_run0_eq

def box27034_15_gram376 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_15_gram376_checked : box27034_15_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram375_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram376_run (by decide +kernel)

private def box27034_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram375_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_15_gram377_run0 : Option (Grid 12) := box27034_15_gram377_run0Rows.map Grid.ofRows
private theorem box27034_15_gram377_run0_eq : (box27034_15_gram375_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_15_gram377_run0 := by decide +kernel

private theorem box27034_15_gram377_run : box27034_15_gram375_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_15_gram377_run0 :=
  box27034_15_gram377_run0_eq

def box27034_15_gram377 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_15_gram377_checked : box27034_15_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram375_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram377_run (by decide +kernel)

def box27034_15_gram375 : Tree 12 := .split 7 0x42b0421021b0b260b430b130b410 4 6 (-52354182665582) box27034_15_gram376 box27034_15_gram377
private theorem box27034_15_gram375_checked : box27034_15_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram375_run box27034_15_gram375_left_eq box27034_15_gram375_right_eq box27034_15_gram376_checked box27034_15_gram377_checked

private def box27034_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram374_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_15_gram378_run0 : Option (Grid 12) := box27034_15_gram378_run0Rows.map Grid.ofRows
private theorem box27034_15_gram378_run0_eq : (box27034_15_gram374_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_15_gram378_run0 := by decide +kernel

private theorem box27034_15_gram378_run : box27034_15_gram374_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_15_gram378_run0 :=
  box27034_15_gram378_run0_eq

def box27034_15_gram378 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_15_gram378_checked : box27034_15_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram374_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram378_run (by decide +kernel)

def box27034_15_gram374 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram375 box27034_15_gram378
private theorem box27034_15_gram374_checked : box27034_15_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram366_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram374_run box27034_15_gram374_left_eq box27034_15_gram374_right_eq box27034_15_gram375_checked box27034_15_gram378_checked

def box27034_15_gram366 : Tree 12 := .split 0 0x0 4 6 (-74831993377562) box27034_15_gram367 box27034_15_gram374
private theorem box27034_15_gram366_checked : box27034_15_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram366_run box27034_15_gram366_left_eq box27034_15_gram366_right_eq box27034_15_gram367_checked box27034_15_gram374_checked

private def box27034_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram365_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_15_gram379_run0 : Option (Grid 12) := box27034_15_gram379_run0Rows.map Grid.ofRows
private theorem box27034_15_gram379_run0_eq : (box27034_15_gram365_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_15_gram379_run0 := by decide +kernel

private theorem box27034_15_gram379_run : box27034_15_gram365_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_15_gram379_run0 :=
  box27034_15_gram379_run0_eq

private def box27034_15_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram379_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram379_left : Option (Grid 12) := box27034_15_gram379_leftRows.map Grid.ofRows
private theorem box27034_15_gram379_left_eq : splitChild? row27034Orientation.signs box27034_15_gram379_run0 0 0 4 6 (-74831993377562) false = box27034_15_gram379_left := by decide +kernel

private def box27034_15_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram379_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram379_right : Option (Grid 12) := box27034_15_gram379_rightRows.map Grid.ofRows
private theorem box27034_15_gram379_right_eq : splitChild? row27034Orientation.signs box27034_15_gram379_run0 0 0 4 6 (-74831993377562) true = box27034_15_gram379_right := by decide +kernel

private def box27034_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram379_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram380_run0 : Option (Grid 12) := box27034_15_gram380_run0Rows.map Grid.ofRows
private theorem box27034_15_gram380_run0_eq : (box27034_15_gram379_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram380_run0 := by decide +kernel

private theorem box27034_15_gram380_run : box27034_15_gram379_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram380_run0 :=
  box27034_15_gram380_run0_eq

private def box27034_15_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram380_run0 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram380_left : Option (Grid 12) := box27034_15_gram380_leftRows.map Grid.ofRows
private theorem box27034_15_gram380_left_eq : splitChild? row27034Orientation.signs box27034_15_gram380_run0 0 0 0 11 (93823002524366) false = box27034_15_gram380_left := by decide +kernel

private def box27034_15_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram380_run0 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram380_right : Option (Grid 12) := box27034_15_gram380_rightRows.map Grid.ofRows
private theorem box27034_15_gram380_right_eq : splitChild? row27034Orientation.signs box27034_15_gram380_run0 0 0 0 11 (93823002524366) true = box27034_15_gram380_right := by decide +kernel

private def box27034_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram380_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_15_gram381_run0 : Option (Grid 12) := box27034_15_gram381_run0Rows.map Grid.ofRows
private theorem box27034_15_gram381_run0_eq : (box27034_15_gram380_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_15_gram381_run0 := by decide +kernel

private theorem box27034_15_gram381_run : box27034_15_gram380_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_15_gram381_run0 :=
  box27034_15_gram381_run0_eq

private def box27034_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram381_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram381_left : Option (Grid 12) := box27034_15_gram381_leftRows.map Grid.ofRows
private theorem box27034_15_gram381_left_eq : splitChild? row27034Orientation.signs box27034_15_gram381_run0 0 0 0 6 (187221046937459) false = box27034_15_gram381_left := by decide +kernel

private def box27034_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram381_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram381_right : Option (Grid 12) := box27034_15_gram381_rightRows.map Grid.ofRows
private theorem box27034_15_gram381_right_eq : splitChild? row27034Orientation.signs box27034_15_gram381_run0 0 0 0 6 (187221046937459) true = box27034_15_gram381_right := by decide +kernel

private def box27034_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram381_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140))).map Grid.toRows)
private def box27034_15_gram382_run0 : Option (Grid 12) := box27034_15_gram382_run0Rows.map Grid.ofRows
private theorem box27034_15_gram382_run0_eq : (box27034_15_gram381_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140)) = box27034_15_gram382_run0 := by decide +kernel

private theorem box27034_15_gram382_run : box27034_15_gram381_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140) = box27034_15_gram382_run0 :=
  box27034_15_gram382_run0_eq

def box27034_15_gram382 : Tree 12 := .close 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140
private theorem box27034_15_gram382_checked : box27034_15_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram381_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram382_run (by decide +kernel)

private def box27034_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram381_right.bind (run row27034Orientation.signs 8 0x631060b24231b26060b2b26061406120))).map Grid.toRows)
private def box27034_15_gram383_run0 : Option (Grid 12) := box27034_15_gram383_run0Rows.map Grid.ofRows
private theorem box27034_15_gram383_run0_eq : (box27034_15_gram381_right.bind (run row27034Orientation.signs 8 0x631060b24231b26060b2b26061406120)) = box27034_15_gram383_run0 := by decide +kernel

private theorem box27034_15_gram383_run : box27034_15_gram381_right.bind (run row27034Orientation.signs 8 0x631060b24231b26060b2b26061406120) = box27034_15_gram383_run0 :=
  box27034_15_gram383_run0_eq

private def box27034_15_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram383_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram383_left : Option (Grid 12) := box27034_15_gram383_leftRows.map Grid.ofRows
private theorem box27034_15_gram383_left_eq : splitChild? row27034Orientation.signs box27034_15_gram383_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram383_left := by decide +kernel

private def box27034_15_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram383_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram383_right : Option (Grid 12) := box27034_15_gram383_rightRows.map Grid.ofRows
private theorem box27034_15_gram383_right_eq : splitChild? row27034Orientation.signs box27034_15_gram383_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram383_right := by decide +kernel

private def box27034_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram383_left.bind (run row27034Orientation.signs 22 0x42303210429632419231423121b0b140b42042969364923121b0b1406310321093649164b460216063406140))).map Grid.toRows)
private def box27034_15_gram384_run0 : Option (Grid 12) := box27034_15_gram384_run0Rows.map Grid.ofRows
private theorem box27034_15_gram384_run0_eq : (box27034_15_gram383_left.bind (run row27034Orientation.signs 22 0x42303210429632419231423121b0b140b42042969364923121b0b1406310321093649164b460216063406140)) = box27034_15_gram384_run0 := by decide +kernel

private theorem box27034_15_gram384_run : box27034_15_gram383_left.bind (run row27034Orientation.signs 22 0x42303210429632419231423121b0b140b42042969364923121b0b1406310321093649164b460216063406140) = box27034_15_gram384_run0 :=
  box27034_15_gram384_run0_eq

def box27034_15_gram384 : Tree 12 := .close 22 0x42303210429632419231423121b0b140b42042969364923121b0b1406310321093649164b460216063406140
private theorem box27034_15_gram384_checked : box27034_15_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram384_run (by decide +kernel)

private def box27034_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram383_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_15_gram385_run0 : Option (Grid 12) := box27034_15_gram385_run0Rows.map Grid.ofRows
private theorem box27034_15_gram385_run0_eq : (box27034_15_gram383_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140)) = box27034_15_gram385_run0 := by decide +kernel

private theorem box27034_15_gram385_run : box27034_15_gram383_right.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140) = box27034_15_gram385_run0 :=
  box27034_15_gram385_run0_eq

def box27034_15_gram385 : Tree 12 := .close 10 0x6420429692313210936491644260216063406140
private theorem box27034_15_gram385_checked : box27034_15_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram385_run (by decide +kernel)

def box27034_15_gram383 : Tree 12 := .split 8 0x631060b24231b26060b2b26061406120 4 6 (-97309804089542) box27034_15_gram384 box27034_15_gram385
private theorem box27034_15_gram383_checked : box27034_15_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram381_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram383_run box27034_15_gram383_left_eq box27034_15_gram383_right_eq box27034_15_gram384_checked box27034_15_gram385_checked

def box27034_15_gram381 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (187221046937459) box27034_15_gram382 box27034_15_gram383
private theorem box27034_15_gram381_checked : box27034_15_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram380_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram381_run box27034_15_gram381_left_eq box27034_15_gram381_right_eq box27034_15_gram382_checked box27034_15_gram383_checked

private def box27034_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram380_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130))).map Grid.toRows)
private def box27034_15_gram386_run0 : Option (Grid 12) := box27034_15_gram386_run0Rows.map Grid.ofRows
private theorem box27034_15_gram386_run0_eq : (box27034_15_gram380_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130)) = box27034_15_gram386_run0 := by decide +kernel

private theorem box27034_15_gram386_run : box27034_15_gram380_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130) = box27034_15_gram386_run0 :=
  box27034_15_gram386_run0_eq

private def box27034_15_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram386_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram386_left : Option (Grid 12) := box27034_15_gram386_leftRows.map Grid.ofRows
private theorem box27034_15_gram386_left_eq : splitChild? row27034Orientation.signs box27034_15_gram386_run0 0 0 0 6 (187221046937459) false = box27034_15_gram386_left := by decide +kernel

private def box27034_15_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram386_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram386_right : Option (Grid 12) := box27034_15_gram386_rightRows.map Grid.ofRows
private theorem box27034_15_gram386_right_eq : splitChild? row27034Orientation.signs box27034_15_gram386_run0 0 0 0 6 (187221046937459) true = box27034_15_gram386_right := by decide +kernel

private def box27034_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram386_left.bind (run row27034Orientation.signs 18 0x6240429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310))).map Grid.toRows)
private def box27034_15_gram387_run0 : Option (Grid 12) := box27034_15_gram387_run0Rows.map Grid.ofRows
private theorem box27034_15_gram387_run0_eq : (box27034_15_gram386_left.bind (run row27034Orientation.signs 18 0x6240429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310)) = box27034_15_gram387_run0 := by decide +kernel

private theorem box27034_15_gram387_run : box27034_15_gram386_left.bind (run row27034Orientation.signs 18 0x6240429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310) = box27034_15_gram387_run0 :=
  box27034_15_gram387_run0_eq

def box27034_15_gram387 : Tree 12 := .close 18 0x6240429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310
private theorem box27034_15_gram387_checked : box27034_15_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram386_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram387_run (by decide +kernel)

private def box27034_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram386_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_15_gram388_run0 : Option (Grid 12) := box27034_15_gram388_run0Rows.map Grid.ofRows
private theorem box27034_15_gram388_run0_eq : (box27034_15_gram386_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120)) = box27034_15_gram388_run0 := by decide +kernel

private theorem box27034_15_gram388_run : box27034_15_gram386_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120) = box27034_15_gram388_run0 :=
  box27034_15_gram388_run0_eq

private def box27034_15_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram388_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box27034_15_gram388_left : Option (Grid 12) := box27034_15_gram388_leftRows.map Grid.ofRows
private theorem box27034_15_gram388_left_eq : splitChild? row27034Orientation.signs box27034_15_gram388_run0 0 0 4 6 (-97309804089542) false = box27034_15_gram388_left := by decide +kernel

private def box27034_15_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram388_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box27034_15_gram388_right : Option (Grid 12) := box27034_15_gram388_rightRows.map Grid.ofRows
private theorem box27034_15_gram388_right_eq : splitChild? row27034Orientation.signs box27034_15_gram388_run0 0 0 4 6 (-97309804089542) true = box27034_15_gram388_right := by decide +kernel

private def box27034_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram388_left.bind (run row27034Orientation.signs 13 0x42303210429692b4b96432412140b420429692b3b96493646340))).map Grid.toRows)
private def box27034_15_gram389_run0 : Option (Grid 12) := box27034_15_gram389_run0Rows.map Grid.ofRows
private theorem box27034_15_gram389_run0_eq : (box27034_15_gram388_left.bind (run row27034Orientation.signs 13 0x42303210429692b4b96432412140b420429692b3b96493646340)) = box27034_15_gram389_run0 := by decide +kernel

private theorem box27034_15_gram389_run : box27034_15_gram388_left.bind (run row27034Orientation.signs 13 0x42303210429692b4b96432412140b420429692b3b96493646340) = box27034_15_gram389_run0 :=
  box27034_15_gram389_run0_eq

def box27034_15_gram389 : Tree 12 := .close 13 0x42303210429692b4b96432412140b420429692b3b96493646340
private theorem box27034_15_gram389_checked : box27034_15_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram388_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram389_run (by decide +kernel)

private def box27034_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram388_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96393646340))).map Grid.toRows)
private def box27034_15_gram390_run0 : Option (Grid 12) := box27034_15_gram390_run0Rows.map Grid.ofRows
private theorem box27034_15_gram390_run0_eq : (box27034_15_gram388_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96393646340)) = box27034_15_gram390_run0 := by decide +kernel

private theorem box27034_15_gram390_run : box27034_15_gram388_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96393646340) = box27034_15_gram390_run0 :=
  box27034_15_gram390_run0_eq

def box27034_15_gram390 : Tree 12 := .close 6 0x6420429692b3b96393646340
private theorem box27034_15_gram390_checked : box27034_15_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram388_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram390_run (by decide +kernel)

def box27034_15_gram388 : Tree 12 := .split 10 0x4231b410b310321021b0b1206310b26061406120 4 6 (-97309804089542) box27034_15_gram389 box27034_15_gram390
private theorem box27034_15_gram388_checked : box27034_15_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram388_run box27034_15_gram388_left_eq box27034_15_gram388_right_eq box27034_15_gram389_checked box27034_15_gram390_checked

def box27034_15_gram386 : Tree 12 := .split 5 0x421021b0b260b430b130 0 6 (187221046937459) box27034_15_gram387 box27034_15_gram388
private theorem box27034_15_gram386_checked : box27034_15_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram380_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram386_run box27034_15_gram386_left_eq box27034_15_gram386_right_eq box27034_15_gram387_checked box27034_15_gram388_checked

def box27034_15_gram380 : Tree 12 := .split 1 0x6140 0 11 (93823002524366) box27034_15_gram381 box27034_15_gram386
private theorem box27034_15_gram380_checked : box27034_15_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram380_run box27034_15_gram380_left_eq box27034_15_gram380_right_eq box27034_15_gram381_checked box27034_15_gram386_checked

private theorem box27034_15_gram391_run : box27034_15_gram379_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram379_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram379_right

private def box27034_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram379_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram391_left : Option (Grid 12) := box27034_15_gram391_leftRows.map Grid.ofRows
private theorem box27034_15_gram391_left_eq : splitChild? row27034Orientation.signs box27034_15_gram379_right 0 0 0 11 (93823002524366) false = box27034_15_gram391_left := by decide +kernel

private def box27034_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram379_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram391_right : Option (Grid 12) := box27034_15_gram391_rightRows.map Grid.ofRows
private theorem box27034_15_gram391_right_eq : splitChild? row27034Orientation.signs box27034_15_gram379_right 0 0 0 11 (93823002524366) true = box27034_15_gram391_right := by decide +kernel

private def box27034_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram391_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_15_gram392_run0 : Option (Grid 12) := box27034_15_gram392_run0Rows.map Grid.ofRows
private theorem box27034_15_gram392_run0_eq : (box27034_15_gram391_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_15_gram392_run0 := by decide +kernel

private theorem box27034_15_gram392_run : box27034_15_gram391_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_15_gram392_run0 :=
  box27034_15_gram392_run0_eq

private def box27034_15_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram392_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram392_left : Option (Grid 12) := box27034_15_gram392_leftRows.map Grid.ofRows
private theorem box27034_15_gram392_left_eq : splitChild? row27034Orientation.signs box27034_15_gram392_run0 0 0 0 6 (187221046937459) false = box27034_15_gram392_left := by decide +kernel

private def box27034_15_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram392_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram392_right : Option (Grid 12) := box27034_15_gram392_rightRows.map Grid.ofRows
private theorem box27034_15_gram392_right_eq : splitChild? row27034Orientation.signs box27034_15_gram392_run0 0 0 0 6 (187221046937459) true = box27034_15_gram392_right := by decide +kernel

private def box27034_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram392_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_15_gram393_run0 : Option (Grid 12) := box27034_15_gram393_run0Rows.map Grid.ofRows
private theorem box27034_15_gram393_run0_eq : (box27034_15_gram392_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_15_gram393_run0 := by decide +kernel

private theorem box27034_15_gram393_run : box27034_15_gram392_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_15_gram393_run0 :=
  box27034_15_gram393_run0_eq

def box27034_15_gram393 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_15_gram393_checked : box27034_15_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram392_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram393_run (by decide +kernel)

private def box27034_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram392_right.bind (run row27034Orientation.signs 10 0x42b0b460b410b160614060b2b26060b2b2606120))).map Grid.toRows)
private def box27034_15_gram394_run0 : Option (Grid 12) := box27034_15_gram394_run0Rows.map Grid.ofRows
private theorem box27034_15_gram394_run0_eq : (box27034_15_gram392_right.bind (run row27034Orientation.signs 10 0x42b0b460b410b160614060b2b26060b2b2606120)) = box27034_15_gram394_run0 := by decide +kernel

private theorem box27034_15_gram394_run : box27034_15_gram392_right.bind (run row27034Orientation.signs 10 0x42b0b460b410b160614060b2b26060b2b2606120) = box27034_15_gram394_run0 :=
  box27034_15_gram394_run0_eq

private def box27034_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram394_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box27034_15_gram394_left : Option (Grid 12) := box27034_15_gram394_leftRows.map Grid.ofRows
private theorem box27034_15_gram394_left_eq : splitChild? row27034Orientation.signs box27034_15_gram394_run0 0 0 4 6 (-52354182665582) false = box27034_15_gram394_left := by decide +kernel

private def box27034_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram394_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box27034_15_gram394_right : Option (Grid 12) := box27034_15_gram394_rightRows.map Grid.ofRows
private theorem box27034_15_gram394_right_eq : splitChild? row27034Orientation.signs box27034_15_gram394_run0 0 0 4 6 (-52354182665582) true = box27034_15_gram394_right := by decide +kernel

private def box27034_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram394_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_15_gram395_run0 : Option (Grid 12) := box27034_15_gram395_run0Rows.map Grid.ofRows
private theorem box27034_15_gram395_run0_eq : (box27034_15_gram394_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_15_gram395_run0 := by decide +kernel

private theorem box27034_15_gram395_run : box27034_15_gram394_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_15_gram395_run0 :=
  box27034_15_gram395_run0_eq

def box27034_15_gram395 : Tree 12 := .close 2 0x42969264
private theorem box27034_15_gram395_checked : box27034_15_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram395_run (by decide +kernel)

private def box27034_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram394_right.bind (run row27034Orientation.signs 5 0x62406420429642b0b460))).map Grid.toRows)
private def box27034_15_gram396_run0 : Option (Grid 12) := box27034_15_gram396_run0Rows.map Grid.ofRows
private theorem box27034_15_gram396_run0_eq : (box27034_15_gram394_right.bind (run row27034Orientation.signs 5 0x62406420429642b0b460)) = box27034_15_gram396_run0 := by decide +kernel

private theorem box27034_15_gram396_run : box27034_15_gram394_right.bind (run row27034Orientation.signs 5 0x62406420429642b0b460) = box27034_15_gram396_run0 :=
  box27034_15_gram396_run0_eq

def box27034_15_gram396 : Tree 12 := .close 5 0x62406420429642b0b460
private theorem box27034_15_gram396_checked : box27034_15_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram396_run (by decide +kernel)

def box27034_15_gram394 : Tree 12 := .split 10 0x42b0b460b410b160614060b2b26060b2b2606120 4 6 (-52354182665582) box27034_15_gram395 box27034_15_gram396
private theorem box27034_15_gram394_checked : box27034_15_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram392_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram394_run box27034_15_gram394_left_eq box27034_15_gram394_right_eq box27034_15_gram395_checked box27034_15_gram396_checked

def box27034_15_gram392 : Tree 12 := .split 2 0xb430b310 0 6 (187221046937459) box27034_15_gram393 box27034_15_gram394
private theorem box27034_15_gram392_checked : box27034_15_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram391_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram392_run box27034_15_gram392_left_eq box27034_15_gram392_right_eq box27034_15_gram393_checked box27034_15_gram394_checked

private def box27034_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram391_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_15_gram397_run0 : Option (Grid 12) := box27034_15_gram397_run0Rows.map Grid.ofRows
private theorem box27034_15_gram397_run0_eq : (box27034_15_gram391_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_15_gram397_run0 := by decide +kernel

private theorem box27034_15_gram397_run : box27034_15_gram391_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_15_gram397_run0 :=
  box27034_15_gram397_run0_eq

private def box27034_15_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram397_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram397_left : Option (Grid 12) := box27034_15_gram397_leftRows.map Grid.ofRows
private theorem box27034_15_gram397_left_eq : splitChild? row27034Orientation.signs box27034_15_gram397_run0 0 0 0 6 (187221046937459) false = box27034_15_gram397_left := by decide +kernel

private def box27034_15_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram397_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram397_right : Option (Grid 12) := box27034_15_gram397_rightRows.map Grid.ofRows
private theorem box27034_15_gram397_right_eq : splitChild? row27034Orientation.signs box27034_15_gram397_run0 0 0 0 6 (187221046937459) true = box27034_15_gram397_right := by decide +kernel

private def box27034_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram397_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_15_gram398_run0 : Option (Grid 12) := box27034_15_gram398_run0Rows.map Grid.ofRows
private theorem box27034_15_gram398_run0_eq : (box27034_15_gram397_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_15_gram398_run0 := by decide +kernel

private theorem box27034_15_gram398_run : box27034_15_gram397_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_15_gram398_run0 :=
  box27034_15_gram398_run0_eq

def box27034_15_gram398 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_15_gram398_checked : box27034_15_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram397_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram398_run (by decide +kernel)

private def box27034_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram397_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_15_gram399_run0 : Option (Grid 12) := box27034_15_gram399_run0Rows.map Grid.ofRows
private theorem box27034_15_gram399_run0_eq : (box27034_15_gram397_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120)) = box27034_15_gram399_run0 := by decide +kernel

private theorem box27034_15_gram399_run : box27034_15_gram397_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120) = box27034_15_gram399_run0 :=
  box27034_15_gram399_run0_eq

def box27034_15_gram399 : Tree 12 := .close 10 0x64204296926464b042b0b460b410b16061406120
private theorem box27034_15_gram399_checked : box27034_15_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram397_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram399_run (by decide +kernel)

def box27034_15_gram397 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (187221046937459) box27034_15_gram398 box27034_15_gram399
private theorem box27034_15_gram397_checked : box27034_15_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram391_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram397_run box27034_15_gram397_left_eq box27034_15_gram397_right_eq box27034_15_gram398_checked box27034_15_gram399_checked

def box27034_15_gram391 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram392 box27034_15_gram397
private theorem box27034_15_gram391_checked : box27034_15_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram391_run box27034_15_gram391_left_eq box27034_15_gram391_right_eq box27034_15_gram392_checked box27034_15_gram397_checked

def box27034_15_gram379 : Tree 12 := .split 1 0x6120 4 6 (-74831993377562) box27034_15_gram380 box27034_15_gram391
private theorem box27034_15_gram379_checked : box27034_15_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram379_run box27034_15_gram379_left_eq box27034_15_gram379_right_eq box27034_15_gram380_checked box27034_15_gram391_checked

def box27034_15_gram365 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27034_15_gram366 box27034_15_gram379
private theorem box27034_15_gram365_checked : box27034_15_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram333_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram365_run box27034_15_gram365_left_eq box27034_15_gram365_right_eq box27034_15_gram366_checked box27034_15_gram379_checked

def box27034_15_gram333 : Tree 12 := .split 0 0x0 0 11 (70647831499352) box27034_15_gram334 box27034_15_gram365
theorem box27034_15_gram333_checked : box27034_15_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram255_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram333_run box27034_15_gram333_left_eq box27034_15_gram333_right_eq box27034_15_gram334_checked box27034_15_gram365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
