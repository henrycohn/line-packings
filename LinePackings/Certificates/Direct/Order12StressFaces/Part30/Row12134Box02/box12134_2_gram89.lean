module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram88_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_2_gram89_run0 : Option (Grid 12) := box12134_2_gram89_run0Rows.map Grid.ofRows
private theorem box12134_2_gram89_run0_eq : (box12134_2_gram88_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_2_gram89_run0 := by decide +kernel

private theorem box12134_2_gram89_run : box12134_2_gram88_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_2_gram89_run0 :=
  box12134_2_gram89_run0_eq

private def box12134_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram89_run0 0 0 9 10 (110324860391599) false).map Grid.toRows)
private def box12134_2_gram89_left : Option (Grid 12) := box12134_2_gram89_leftRows.map Grid.ofRows
private theorem box12134_2_gram89_left_eq : splitChild? row12134Orientation.signs box12134_2_gram89_run0 0 0 9 10 (110324860391599) false = box12134_2_gram89_left := by decide +kernel

private def box12134_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram89_run0 0 0 9 10 (110324860391599) true).map Grid.toRows)
private def box12134_2_gram89_right : Option (Grid 12) := box12134_2_gram89_rightRows.map Grid.ofRows
private theorem box12134_2_gram89_right_eq : splitChild? row12134Orientation.signs box12134_2_gram89_run0 0 0 9 10 (110324860391599) true = box12134_2_gram89_right := by decide +kernel

private def box12134_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram89_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_2_gram90_run0 : Option (Grid 12) := box12134_2_gram90_run0Rows.map Grid.ofRows
private theorem box12134_2_gram90_run0_eq : (box12134_2_gram89_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_2_gram90_run0 := by decide +kernel

private theorem box12134_2_gram90_run : box12134_2_gram89_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_2_gram90_run0 :=
  box12134_2_gram90_run0_eq

private def box12134_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram90_run0 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram90_left : Option (Grid 12) := box12134_2_gram90_leftRows.map Grid.ofRows
private theorem box12134_2_gram90_left_eq : splitChild? row12134Orientation.signs box12134_2_gram90_run0 0 0 3 9 (157610525625455) false = box12134_2_gram90_left := by decide +kernel

private def box12134_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram90_run0 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram90_right : Option (Grid 12) := box12134_2_gram90_rightRows.map Grid.ofRows
private theorem box12134_2_gram90_right_eq : splitChild? row12134Orientation.signs box12134_2_gram90_run0 0 0 3 9 (157610525625455) true = box12134_2_gram90_right := by decide +kernel

private theorem box12134_2_gram91_run : box12134_2_gram90_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram90_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram90_left

private def box12134_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram90_left 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram91_left : Option (Grid 12) := box12134_2_gram91_leftRows.map Grid.ofRows
private theorem box12134_2_gram91_left_eq : splitChild? row12134Orientation.signs box12134_2_gram90_left 0 0 3 10 (-157610525625456) false = box12134_2_gram91_left := by decide +kernel

private def box12134_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram90_left 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram91_right : Option (Grid 12) := box12134_2_gram91_rightRows.map Grid.ofRows
private theorem box12134_2_gram91_right_eq : splitChild? row12134Orientation.signs box12134_2_gram90_left 0 0 3 10 (-157610525625456) true = box12134_2_gram91_right := by decide +kernel

private def box12134_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram91_left.bind (run row12134Orientation.signs 16 0x704140317430431071949783918381734073874370848493403143a787a3a873))).map Grid.toRows)
private def box12134_2_gram92_run0 : Option (Grid 12) := box12134_2_gram92_run0Rows.map Grid.ofRows
private theorem box12134_2_gram92_run0_eq : (box12134_2_gram91_left.bind (run row12134Orientation.signs 16 0x704140317430431071949783918381734073874370848493403143a787a3a873)) = box12134_2_gram92_run0 := by decide +kernel

private theorem box12134_2_gram92_run : box12134_2_gram91_left.bind (run row12134Orientation.signs 16 0x704140317430431071949783918381734073874370848493403143a787a3a873) = box12134_2_gram92_run0 :=
  box12134_2_gram92_run0_eq

def box12134_2_gram92 : Tree 12 := .close 16 0x704140317430431071949783918381734073874370848493403143a787a3a873
private theorem box12134_2_gram92_checked : box12134_2_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram92_run (by decide +kernel)

private theorem box12134_2_gram93_run : box12134_2_gram91_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram91_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram91_right

private def box12134_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram91_right 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram93_left : Option (Grid 12) := box12134_2_gram93_leftRows.map Grid.ofRows
private theorem box12134_2_gram93_left_eq : splitChild? row12134Orientation.signs box12134_2_gram91_right 0 0 9 10 (63039195157742) false = box12134_2_gram93_left := by decide +kernel

private def box12134_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram91_right 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram93_right : Option (Grid 12) := box12134_2_gram93_rightRows.map Grid.ofRows
private theorem box12134_2_gram93_right_eq : splitChild? row12134Orientation.signs box12134_2_gram91_right 0 0 9 10 (63039195157742) true = box12134_2_gram93_right := by decide +kernel

private def box12134_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram93_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_2_gram94_run0 : Option (Grid 12) := box12134_2_gram94_run0Rows.map Grid.ofRows
private theorem box12134_2_gram94_run0_eq : (box12134_2_gram93_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4)) = box12134_2_gram94_run0 := by decide +kernel

private theorem box12134_2_gram94_run : box12134_2_gram93_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4) = box12134_2_gram94_run0 :=
  box12134_2_gram94_run0_eq

private def box12134_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram94_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box12134_2_gram94_left : Option (Grid 12) := box12134_2_gram94_leftRows.map Grid.ofRows
private theorem box12134_2_gram94_left_eq : splitChild? row12134Orientation.signs box12134_2_gram94_run0 0 0 3 10 (-133967693008528) false = box12134_2_gram94_left := by decide +kernel

private def box12134_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram94_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box12134_2_gram94_right : Option (Grid 12) := box12134_2_gram94_rightRows.map Grid.ofRows
private theorem box12134_2_gram94_right_eq : splitChild? row12134Orientation.signs box12134_2_gram94_run0 0 0 3 10 (-133967693008528) true = box12134_2_gram94_right := by decide +kernel

private def box12134_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram94_left.bind (run row12134Orientation.signs 8 0x91a7a197917497839183817387a3a173))).map Grid.toRows)
private def box12134_2_gram95_run0 : Option (Grid 12) := box12134_2_gram95_run0Rows.map Grid.ofRows
private theorem box12134_2_gram95_run0_eq : (box12134_2_gram94_left.bind (run row12134Orientation.signs 8 0x91a7a197917497839183817387a3a173)) = box12134_2_gram95_run0 := by decide +kernel

private theorem box12134_2_gram95_run : box12134_2_gram94_left.bind (run row12134Orientation.signs 8 0x91a7a197917497839183817387a3a173) = box12134_2_gram95_run0 :=
  box12134_2_gram95_run0_eq

def box12134_2_gram95 : Tree 12 := .close 8 0x91a7a197917497839183817387a3a173
private theorem box12134_2_gram95_checked : box12134_2_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram95_run (by decide +kernel)

private def box12134_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram94_right.bind (run row12134Orientation.signs 19 0x3194917497a39783874093ba43bab3a9b3a7a9b4b794b394849397834031b4a943a9a9b487a3))).map Grid.toRows)
private def box12134_2_gram96_run0 : Option (Grid 12) := box12134_2_gram96_run0Rows.map Grid.ofRows
private theorem box12134_2_gram96_run0_eq : (box12134_2_gram94_right.bind (run row12134Orientation.signs 19 0x3194917497a39783874093ba43bab3a9b3a7a9b4b794b394849397834031b4a943a9a9b487a3)) = box12134_2_gram96_run0 := by decide +kernel

private theorem box12134_2_gram96_run : box12134_2_gram94_right.bind (run row12134Orientation.signs 19 0x3194917497a39783874093ba43bab3a9b3a7a9b4b794b394849397834031b4a943a9a9b487a3) = box12134_2_gram96_run0 :=
  box12134_2_gram96_run0_eq

def box12134_2_gram96 : Tree 12 := .close 19 0x3194917497a39783874093ba43bab3a9b3a7a9b4b794b394849397834031b4a943a9a9b487a3
private theorem box12134_2_gram96_checked : box12134_2_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram96_run (by decide +kernel)

def box12134_2_gram94 : Tree 12 := .split 6 0xb4a9a9b4b4a9a9b4b4a997a4 3 10 (-133967693008528) box12134_2_gram95 box12134_2_gram96
private theorem box12134_2_gram94_checked : box12134_2_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram94_run box12134_2_gram94_left_eq box12134_2_gram94_right_eq box12134_2_gram95_checked box12134_2_gram96_checked

private def box12134_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_2_gram97_run0 : Option (Grid 12) := box12134_2_gram97_run0Rows.map Grid.ofRows
private theorem box12134_2_gram97_run0_eq : (box12134_2_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_2_gram97_run0 := by decide +kernel

private theorem box12134_2_gram97_run : box12134_2_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_2_gram97_run0 :=
  box12134_2_gram97_run0_eq

private def box12134_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram97_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box12134_2_gram97_left : Option (Grid 12) := box12134_2_gram97_leftRows.map Grid.ofRows
private theorem box12134_2_gram97_left_eq : splitChild? row12134Orientation.signs box12134_2_gram97_run0 0 0 3 10 (-133967693008528) false = box12134_2_gram97_left := by decide +kernel

private def box12134_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram97_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box12134_2_gram97_right : Option (Grid 12) := box12134_2_gram97_rightRows.map Grid.ofRows
private theorem box12134_2_gram97_right_eq : splitChild? row12134Orientation.signs box12134_2_gram97_run0 0 0 3 10 (-133967693008528) true = box12134_2_gram97_right := by decide +kernel

private def box12134_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram97_left.bind (run row12134Orientation.signs 5 0xb79497839183817387a3))).map Grid.toRows)
private def box12134_2_gram98_run0 : Option (Grid 12) := box12134_2_gram98_run0Rows.map Grid.ofRows
private theorem box12134_2_gram98_run0_eq : (box12134_2_gram97_left.bind (run row12134Orientation.signs 5 0xb79497839183817387a3)) = box12134_2_gram98_run0 := by decide +kernel

private theorem box12134_2_gram98_run : box12134_2_gram97_left.bind (run row12134Orientation.signs 5 0xb79497839183817387a3) = box12134_2_gram98_run0 :=
  box12134_2_gram98_run0_eq

private def box12134_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram98_run0 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram98_left : Option (Grid 12) := box12134_2_gram98_leftRows.map Grid.ofRows
private theorem box12134_2_gram98_left_eq : splitChild? row12134Orientation.signs box12134_2_gram98_run0 0 0 9 10 (86682027774670) false = box12134_2_gram98_left := by decide +kernel

private def box12134_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram98_run0 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram98_right : Option (Grid 12) := box12134_2_gram98_rightRows.map Grid.ofRows
private theorem box12134_2_gram98_right_eq : splitChild? row12134Orientation.signs box12134_2_gram98_run0 0 0 9 10 (86682027774670) true = box12134_2_gram98_right := by decide +kernel

private def box12134_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram98_left.bind (run row12134Orientation.signs 5 0x918791748793974197a4))).map Grid.toRows)
private def box12134_2_gram99_run0 : Option (Grid 12) := box12134_2_gram99_run0Rows.map Grid.ofRows
private theorem box12134_2_gram99_run0_eq : (box12134_2_gram98_left.bind (run row12134Orientation.signs 5 0x918791748793974197a4)) = box12134_2_gram99_run0 := by decide +kernel

private theorem box12134_2_gram99_run : box12134_2_gram98_left.bind (run row12134Orientation.signs 5 0x918791748793974197a4) = box12134_2_gram99_run0 :=
  box12134_2_gram99_run0_eq

def box12134_2_gram99 : Tree 12 := .close 5 0x918791748793974197a4
private theorem box12134_2_gram99_checked : box12134_2_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram99_run (by decide +kernel)

private def box12134_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram98_right.bind (run row12134Orientation.signs 5 0x918791748793974197ba))).map Grid.toRows)
private def box12134_2_gram100_run0 : Option (Grid 12) := box12134_2_gram100_run0Rows.map Grid.ofRows
private theorem box12134_2_gram100_run0_eq : (box12134_2_gram98_right.bind (run row12134Orientation.signs 5 0x918791748793974197ba)) = box12134_2_gram100_run0 := by decide +kernel

private theorem box12134_2_gram100_run : box12134_2_gram98_right.bind (run row12134Orientation.signs 5 0x918791748793974197ba) = box12134_2_gram100_run0 :=
  box12134_2_gram100_run0_eq

def box12134_2_gram100 : Tree 12 := .close 5 0x918791748793974197ba
private theorem box12134_2_gram100_checked : box12134_2_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram100_run (by decide +kernel)

def box12134_2_gram98 : Tree 12 := .split 5 0xb79497839183817387a3 9 10 (86682027774670) box12134_2_gram99 box12134_2_gram100
private theorem box12134_2_gram98_checked : box12134_2_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram98_run box12134_2_gram98_left_eq box12134_2_gram98_right_eq box12134_2_gram99_checked box12134_2_gram100_checked

private def box12134_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram97_right.bind (run row12134Orientation.signs 2 0x817387a3))).map Grid.toRows)
private def box12134_2_gram101_run0 : Option (Grid 12) := box12134_2_gram101_run0Rows.map Grid.ofRows
private theorem box12134_2_gram101_run0_eq : (box12134_2_gram97_right.bind (run row12134Orientation.signs 2 0x817387a3)) = box12134_2_gram101_run0 := by decide +kernel

private theorem box12134_2_gram101_run : box12134_2_gram97_right.bind (run row12134Orientation.signs 2 0x817387a3) = box12134_2_gram101_run0 :=
  box12134_2_gram101_run0_eq

private def box12134_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram101_run0 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram101_left : Option (Grid 12) := box12134_2_gram101_leftRows.map Grid.ofRows
private theorem box12134_2_gram101_left_eq : splitChild? row12134Orientation.signs box12134_2_gram101_run0 0 0 9 10 (86682027774670) false = box12134_2_gram101_left := by decide +kernel

private def box12134_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram101_run0 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram101_right : Option (Grid 12) := box12134_2_gram101_rightRows.map Grid.ofRows
private theorem box12134_2_gram101_right_eq : splitChild? row12134Orientation.signs box12134_2_gram101_run0 0 0 9 10 (86682027774670) true = box12134_2_gram101_right := by decide +kernel

private def box12134_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram101_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_2_gram102_run0 : Option (Grid 12) := box12134_2_gram102_run0Rows.map Grid.ofRows
private theorem box12134_2_gram102_run0_eq : (box12134_2_gram101_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_2_gram102_run0 := by decide +kernel

private theorem box12134_2_gram102_run : box12134_2_gram101_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_2_gram102_run0 :=
  box12134_2_gram102_run0_eq

private def box12134_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram102_run0 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram102_left : Option (Grid 12) := box12134_2_gram102_leftRows.map Grid.ofRows
private theorem box12134_2_gram102_left_eq : splitChild? row12134Orientation.signs box12134_2_gram102_run0 0 0 3 9 (133967693008527) false = box12134_2_gram102_left := by decide +kernel

private def box12134_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram102_run0 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram102_right : Option (Grid 12) := box12134_2_gram102_rightRows.map Grid.ofRows
private theorem box12134_2_gram102_right_eq : splitChild? row12134Orientation.signs box12134_2_gram102_run0 0 0 3 9 (133967693008527) true = box12134_2_gram102_right := by decide +kernel

private def box12134_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram102_left.bind (run row12134Orientation.signs 12 0x807470a38493a073a043403143b943a9b3a7b794b3949783))).map Grid.toRows)
private def box12134_2_gram103_run0 : Option (Grid 12) := box12134_2_gram103_run0Rows.map Grid.ofRows
private theorem box12134_2_gram103_run0_eq : (box12134_2_gram102_left.bind (run row12134Orientation.signs 12 0x807470a38493a073a043403143b943a9b3a7b794b3949783)) = box12134_2_gram103_run0 := by decide +kernel

private theorem box12134_2_gram103_run : box12134_2_gram102_left.bind (run row12134Orientation.signs 12 0x807470a38493a073a043403143b943a9b3a7b794b3949783) = box12134_2_gram103_run0 :=
  box12134_2_gram103_run0_eq

def box12134_2_gram103 : Tree 12 := .close 12 0x807470a38493a073a043403143b943a9b3a7b794b3949783
private theorem box12134_2_gram103_checked : box12134_2_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram102_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram103_run (by decide +kernel)

private def box12134_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram102_right.bind (run row12134Orientation.signs 13 0x807487938493978397418741403143a987a3a893849381939183))).map Grid.toRows)
private def box12134_2_gram104_run0 : Option (Grid 12) := box12134_2_gram104_run0Rows.map Grid.ofRows
private theorem box12134_2_gram104_run0_eq : (box12134_2_gram102_right.bind (run row12134Orientation.signs 13 0x807487938493978397418741403143a987a3a893849381939183)) = box12134_2_gram104_run0 := by decide +kernel

private theorem box12134_2_gram104_run : box12134_2_gram102_right.bind (run row12134Orientation.signs 13 0x807487938493978397418741403143a987a3a893849381939183) = box12134_2_gram104_run0 :=
  box12134_2_gram104_run0_eq

def box12134_2_gram104 : Tree 12 := .close 13 0x807487938493978397418741403143a987a3a893849381939183
private theorem box12134_2_gram104_checked : box12134_2_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram102_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram104_run (by decide +kernel)

def box12134_2_gram102 : Tree 12 := .split 2 0xb4a997a4 3 9 (133967693008527) box12134_2_gram103 box12134_2_gram104
private theorem box12134_2_gram102_checked : box12134_2_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram101_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram102_run box12134_2_gram102_left_eq box12134_2_gram102_right_eq box12134_2_gram103_checked box12134_2_gram104_checked

private def box12134_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram101_right.bind (run row12134Orientation.signs 4 0x9183817387a3a893))).map Grid.toRows)
private def box12134_2_gram105_run0 : Option (Grid 12) := box12134_2_gram105_run0Rows.map Grid.ofRows
private theorem box12134_2_gram105_run0_eq : (box12134_2_gram101_right.bind (run row12134Orientation.signs 4 0x9183817387a3a893)) = box12134_2_gram105_run0 := by decide +kernel

private theorem box12134_2_gram105_run : box12134_2_gram101_right.bind (run row12134Orientation.signs 4 0x9183817387a3a893) = box12134_2_gram105_run0 :=
  box12134_2_gram105_run0_eq

private def box12134_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram105_run0 0 0 3 9 (133967693008527) false).map Grid.toRows)
private def box12134_2_gram105_left : Option (Grid 12) := box12134_2_gram105_leftRows.map Grid.ofRows
private theorem box12134_2_gram105_left_eq : splitChild? row12134Orientation.signs box12134_2_gram105_run0 0 0 3 9 (133967693008527) false = box12134_2_gram105_left := by decide +kernel

private def box12134_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram105_run0 0 0 3 9 (133967693008527) true).map Grid.toRows)
private def box12134_2_gram105_right : Option (Grid 12) := box12134_2_gram105_rightRows.map Grid.ofRows
private theorem box12134_2_gram105_right_eq : splitChild? row12134Orientation.signs box12134_2_gram105_run0 0 0 3 9 (133967693008527) true = box12134_2_gram105_right := by decide +kernel

private def box12134_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram105_left.bind (run row12134Orientation.signs 8 0x97a39783974197bab79487a3a8939783))).map Grid.toRows)
private def box12134_2_gram106_run0 : Option (Grid 12) := box12134_2_gram106_run0Rows.map Grid.ofRows
private theorem box12134_2_gram106_run0_eq : (box12134_2_gram105_left.bind (run row12134Orientation.signs 8 0x97a39783974197bab79487a3a8939783)) = box12134_2_gram106_run0 := by decide +kernel

private theorem box12134_2_gram106_run : box12134_2_gram105_left.bind (run row12134Orientation.signs 8 0x97a39783974197bab79487a3a8939783) = box12134_2_gram106_run0 :=
  box12134_2_gram106_run0_eq

def box12134_2_gram106 : Tree 12 := .close 8 0x97a39783974197bab79487a3a8939783
private theorem box12134_2_gram106_checked : box12134_2_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram105_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram106_run (by decide +kernel)

private def box12134_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram105_right.bind (run row12134Orientation.signs 6 0x978397418741849381939183))).map Grid.toRows)
private def box12134_2_gram107_run0 : Option (Grid 12) := box12134_2_gram107_run0Rows.map Grid.ofRows
private theorem box12134_2_gram107_run0_eq : (box12134_2_gram105_right.bind (run row12134Orientation.signs 6 0x978397418741849381939183)) = box12134_2_gram107_run0 := by decide +kernel

private theorem box12134_2_gram107_run : box12134_2_gram105_right.bind (run row12134Orientation.signs 6 0x978397418741849381939183) = box12134_2_gram107_run0 :=
  box12134_2_gram107_run0_eq

def box12134_2_gram107 : Tree 12 := .close 6 0x978397418741849381939183
private theorem box12134_2_gram107_checked : box12134_2_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram107_run (by decide +kernel)

def box12134_2_gram105 : Tree 12 := .split 4 0x9183817387a3a893 3 9 (133967693008527) box12134_2_gram106 box12134_2_gram107
private theorem box12134_2_gram105_checked : box12134_2_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram101_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram105_run box12134_2_gram105_left_eq box12134_2_gram105_right_eq box12134_2_gram106_checked box12134_2_gram107_checked

def box12134_2_gram101 : Tree 12 := .split 2 0x817387a3 9 10 (86682027774670) box12134_2_gram102 box12134_2_gram105
private theorem box12134_2_gram101_checked : box12134_2_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram101_run box12134_2_gram101_left_eq box12134_2_gram101_right_eq box12134_2_gram102_checked box12134_2_gram105_checked

def box12134_2_gram97 : Tree 12 := .split 1 0xb4a9 3 10 (-133967693008528) box12134_2_gram98 box12134_2_gram101
private theorem box12134_2_gram97_checked : box12134_2_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram97_run box12134_2_gram97_left_eq box12134_2_gram97_right_eq box12134_2_gram98_checked box12134_2_gram101_checked

def box12134_2_gram93 : Tree 12 := .split 0 0x0 9 10 (63039195157742) box12134_2_gram94 box12134_2_gram97
private theorem box12134_2_gram93_checked : box12134_2_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram93_run box12134_2_gram93_left_eq box12134_2_gram93_right_eq box12134_2_gram94_checked box12134_2_gram97_checked

def box12134_2_gram91 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box12134_2_gram92 box12134_2_gram93
private theorem box12134_2_gram91_checked : box12134_2_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram90_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram91_run box12134_2_gram91_left_eq box12134_2_gram91_right_eq box12134_2_gram92_checked box12134_2_gram93_checked

private def box12134_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram90_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_2_gram108_run0 : Option (Grid 12) := box12134_2_gram108_run0Rows.map Grid.ofRows
private theorem box12134_2_gram108_run0_eq : (box12134_2_gram90_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_2_gram108_run0 := by decide +kernel

private theorem box12134_2_gram108_run : box12134_2_gram90_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_2_gram108_run0 :=
  box12134_2_gram108_run0_eq

private def box12134_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram108_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram108_left : Option (Grid 12) := box12134_2_gram108_leftRows.map Grid.ofRows
private theorem box12134_2_gram108_left_eq : splitChild? row12134Orientation.signs box12134_2_gram108_run0 0 0 3 10 (-157610525625456) false = box12134_2_gram108_left := by decide +kernel

private def box12134_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram108_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram108_right : Option (Grid 12) := box12134_2_gram108_rightRows.map Grid.ofRows
private theorem box12134_2_gram108_right_eq : splitChild? row12134Orientation.signs box12134_2_gram108_run0 0 0 3 10 (-157610525625456) true = box12134_2_gram108_right := by decide +kernel

private def box12134_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873))).map Grid.toRows)
private def box12134_2_gram109_run0 : Option (Grid 12) := box12134_2_gram109_run0Rows.map Grid.ofRows
private theorem box12134_2_gram109_run0_eq : (box12134_2_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873)) = box12134_2_gram109_run0 := by decide +kernel

private theorem box12134_2_gram109_run : box12134_2_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873) = box12134_2_gram109_run0 :=
  box12134_2_gram109_run0_eq

def box12134_2_gram109 : Tree 12 := .close 5 0x4398847143a787a3a873
private theorem box12134_2_gram109_checked : box12134_2_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram109_run (by decide +kernel)

private def box12134_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram108_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_2_gram110_run0 : Option (Grid 12) := box12134_2_gram110_run0Rows.map Grid.ofRows
private theorem box12134_2_gram110_run0_eq : (box12134_2_gram108_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_2_gram110_run0 := by decide +kernel

private theorem box12134_2_gram110_run : box12134_2_gram108_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_2_gram110_run0 :=
  box12134_2_gram110_run0_eq

private def box12134_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram110_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram110_left : Option (Grid 12) := box12134_2_gram110_leftRows.map Grid.ofRows
private theorem box12134_2_gram110_left_eq : splitChild? row12134Orientation.signs box12134_2_gram110_run0 0 0 9 10 (63039195157742) false = box12134_2_gram110_left := by decide +kernel

private def box12134_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram110_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram110_right : Option (Grid 12) := box12134_2_gram110_rightRows.map Grid.ofRows
private theorem box12134_2_gram110_right_eq : splitChild? row12134Orientation.signs box12134_2_gram110_run0 0 0 9 10 (63039195157742) true = box12134_2_gram110_right := by decide +kernel

private def box12134_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram110_left.bind (run row12134Orientation.signs 11 0x43a94398a9b484b9b8a9b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_2_gram111_run0 : Option (Grid 12) := box12134_2_gram111_run0Rows.map Grid.ofRows
private theorem box12134_2_gram111_run0_eq : (box12134_2_gram110_left.bind (run row12134Orientation.signs 11 0x43a94398a9b484b9b8a9b4a9a9b4b4a9a9b4b4a997a4)) = box12134_2_gram111_run0 := by decide +kernel

private theorem box12134_2_gram111_run : box12134_2_gram110_left.bind (run row12134Orientation.signs 11 0x43a94398a9b484b9b8a9b4a9a9b4b4a9a9b4b4a997a4) = box12134_2_gram111_run0 :=
  box12134_2_gram111_run0_eq

private def box12134_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram111_run0 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram111_left : Option (Grid 12) := box12134_2_gram111_leftRows.map Grid.ofRows
private theorem box12134_2_gram111_left_eq : splitChild? row12134Orientation.signs box12134_2_gram111_run0 0 0 3 9 (181253358242383) false = box12134_2_gram111_left := by decide +kernel

private def box12134_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram111_run0 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram111_right : Option (Grid 12) := box12134_2_gram111_rightRows.map Grid.ofRows
private theorem box12134_2_gram111_right_eq : splitChild? row12134Orientation.signs box12134_2_gram111_run0 0 0 3 9 (181253358242383) true = box12134_2_gram111_right := by decide +kernel

private def box12134_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram111_left.bind (run row12134Orientation.signs 10 0xa931a197a194917497839143874143a984938193))).map Grid.toRows)
private def box12134_2_gram112_run0 : Option (Grid 12) := box12134_2_gram112_run0Rows.map Grid.ofRows
private theorem box12134_2_gram112_run0_eq : (box12134_2_gram111_left.bind (run row12134Orientation.signs 10 0xa931a197a194917497839143874143a984938193)) = box12134_2_gram112_run0 := by decide +kernel

private theorem box12134_2_gram112_run : box12134_2_gram111_left.bind (run row12134Orientation.signs 10 0xa931a197a194917497839143874143a984938193) = box12134_2_gram112_run0 :=
  box12134_2_gram112_run0_eq

def box12134_2_gram112 : Tree 12 := .close 10 0xa931a197a194917497839143874143a984938193
private theorem box12134_2_gram112_checked : box12134_2_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram111_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram112_run (by decide +kernel)

private def box12134_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram111_right.bind (run row12134Orientation.signs 7 0x91a7a19491749783873181939183))).map Grid.toRows)
private def box12134_2_gram113_run0 : Option (Grid 12) := box12134_2_gram113_run0Rows.map Grid.ofRows
private theorem box12134_2_gram113_run0_eq : (box12134_2_gram111_right.bind (run row12134Orientation.signs 7 0x91a7a19491749783873181939183)) = box12134_2_gram113_run0 := by decide +kernel

private theorem box12134_2_gram113_run : box12134_2_gram111_right.bind (run row12134Orientation.signs 7 0x91a7a19491749783873181939183) = box12134_2_gram113_run0 :=
  box12134_2_gram113_run0_eq

def box12134_2_gram113 : Tree 12 := .close 7 0x91a7a19491749783873181939183
private theorem box12134_2_gram113_checked : box12134_2_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram113_run (by decide +kernel)

def box12134_2_gram111 : Tree 12 := .split 11 0x43a94398a9b484b9b8a9b4a9a9b4b4a9a9b4b4a997a4 3 9 (181253358242383) box12134_2_gram112 box12134_2_gram113
private theorem box12134_2_gram111_checked : box12134_2_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram110_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram111_run box12134_2_gram111_left_eq box12134_2_gram111_right_eq box12134_2_gram112_checked box12134_2_gram113_checked

private def box12134_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_2_gram114_run0 : Option (Grid 12) := box12134_2_gram114_run0Rows.map Grid.ofRows
private theorem box12134_2_gram114_run0_eq : (box12134_2_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_2_gram114_run0 := by decide +kernel

private theorem box12134_2_gram114_run : box12134_2_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_2_gram114_run0 :=
  box12134_2_gram114_run0_eq

private def box12134_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram114_run0 0 0 3 9 (181253358242383) false).map Grid.toRows)
private def box12134_2_gram114_left : Option (Grid 12) := box12134_2_gram114_leftRows.map Grid.ofRows
private theorem box12134_2_gram114_left_eq : splitChild? row12134Orientation.signs box12134_2_gram114_run0 0 0 3 9 (181253358242383) false = box12134_2_gram114_left := by decide +kernel

private def box12134_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram114_run0 0 0 3 9 (181253358242383) true).map Grid.toRows)
private def box12134_2_gram114_right : Option (Grid 12) := box12134_2_gram114_rightRows.map Grid.ofRows
private theorem box12134_2_gram114_right_eq : splitChild? row12134Orientation.signs box12134_2_gram114_run0 0 0 3 9 (181253358242383) true = box12134_2_gram114_right := by decide +kernel

private def box12134_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193))).map Grid.toRows)
private def box12134_2_gram115_run0 : Option (Grid 12) := box12134_2_gram115_run0Rows.map Grid.ofRows
private theorem box12134_2_gram115_run0_eq : (box12134_2_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193)) = box12134_2_gram115_run0 := by decide +kernel

private theorem box12134_2_gram115_run : box12134_2_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193) = box12134_2_gram115_run0 :=
  box12134_2_gram115_run0_eq

def box12134_2_gram115 : Tree 12 := .close 4 0x3041439884718193
private theorem box12134_2_gram115_checked : box12134_2_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram114_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram115_run (by decide +kernel)

private def box12134_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram114_right.bind (run row12134Orientation.signs 11 0x43104398409890a490a3a07370818471403143988193))).map Grid.toRows)
private def box12134_2_gram116_run0 : Option (Grid 12) := box12134_2_gram116_run0Rows.map Grid.ofRows
private theorem box12134_2_gram116_run0_eq : (box12134_2_gram114_right.bind (run row12134Orientation.signs 11 0x43104398409890a490a3a07370818471403143988193)) = box12134_2_gram116_run0 := by decide +kernel

private theorem box12134_2_gram116_run : box12134_2_gram114_right.bind (run row12134Orientation.signs 11 0x43104398409890a490a3a07370818471403143988193) = box12134_2_gram116_run0 :=
  box12134_2_gram116_run0_eq

def box12134_2_gram116 : Tree 12 := .close 11 0x43104398409890a490a3a07370818471403143988193
private theorem box12134_2_gram116_checked : box12134_2_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram114_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram116_run (by decide +kernel)

def box12134_2_gram114 : Tree 12 := .split 2 0x84b9b4a9 3 9 (181253358242383) box12134_2_gram115 box12134_2_gram116
private theorem box12134_2_gram114_checked : box12134_2_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram114_run box12134_2_gram114_left_eq box12134_2_gram114_right_eq box12134_2_gram115_checked box12134_2_gram116_checked

def box12134_2_gram110 : Tree 12 := .split 1 0x87a3 9 10 (63039195157742) box12134_2_gram111 box12134_2_gram114
private theorem box12134_2_gram110_checked : box12134_2_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram108_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram110_run box12134_2_gram110_left_eq box12134_2_gram110_right_eq box12134_2_gram111_checked box12134_2_gram114_checked

def box12134_2_gram108 : Tree 12 := .split 2 0x81939183 3 10 (-157610525625456) box12134_2_gram109 box12134_2_gram110
private theorem box12134_2_gram108_checked : box12134_2_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram90_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram108_run box12134_2_gram108_left_eq box12134_2_gram108_right_eq box12134_2_gram109_checked box12134_2_gram110_checked

def box12134_2_gram90 : Tree 12 := .split 1 0x97a4 3 9 (157610525625455) box12134_2_gram91 box12134_2_gram108
private theorem box12134_2_gram90_checked : box12134_2_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram90_run box12134_2_gram90_left_eq box12134_2_gram90_right_eq box12134_2_gram91_checked box12134_2_gram108_checked

private def box12134_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_2_gram117_run0 : Option (Grid 12) := box12134_2_gram117_run0Rows.map Grid.ofRows
private theorem box12134_2_gram117_run0_eq : (box12134_2_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_2_gram117_run0 := by decide +kernel

private theorem box12134_2_gram117_run : box12134_2_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_2_gram117_run0 :=
  box12134_2_gram117_run0_eq

private def box12134_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram117_run0 0 0 3 9 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram117_left : Option (Grid 12) := box12134_2_gram117_leftRows.map Grid.ofRows
private theorem box12134_2_gram117_left_eq : splitChild? row12134Orientation.signs box12134_2_gram117_run0 0 0 3 9 (157610525625455) false = box12134_2_gram117_left := by decide +kernel

private def box12134_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram117_run0 0 0 3 9 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram117_right : Option (Grid 12) := box12134_2_gram117_rightRows.map Grid.ofRows
private theorem box12134_2_gram117_right_eq : splitChild? row12134Orientation.signs box12134_2_gram117_run0 0 0 3 9 (157610525625455) true = box12134_2_gram117_right := by decide +kernel

private def box12134_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram117_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_2_gram118_run0 : Option (Grid 12) := box12134_2_gram118_run0Rows.map Grid.ofRows
private theorem box12134_2_gram118_run0_eq : (box12134_2_gram117_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_2_gram118_run0 := by decide +kernel

private theorem box12134_2_gram118_run : box12134_2_gram117_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_2_gram118_run0 :=
  box12134_2_gram118_run0_eq

private def box12134_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram118_run0 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram118_left : Option (Grid 12) := box12134_2_gram118_leftRows.map Grid.ofRows
private theorem box12134_2_gram118_left_eq : splitChild? row12134Orientation.signs box12134_2_gram118_run0 0 0 3 10 (-157610525625456) false = box12134_2_gram118_left := by decide +kernel

private def box12134_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram118_run0 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram118_right : Option (Grid 12) := box12134_2_gram118_rightRows.map Grid.ofRows
private theorem box12134_2_gram118_right_eq : splitChild? row12134Orientation.signs box12134_2_gram118_run0 0 0 3 10 (-157610525625456) true = box12134_2_gram118_right := by decide +kernel

private def box12134_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram118_left.bind (run row12134Orientation.signs 12 0x874181748493874384a174a143a1a19487a391a3a983a873))).map Grid.toRows)
private def box12134_2_gram119_run0 : Option (Grid 12) := box12134_2_gram119_run0Rows.map Grid.ofRows
private theorem box12134_2_gram119_run0_eq : (box12134_2_gram118_left.bind (run row12134Orientation.signs 12 0x874181748493874384a174a143a1a19487a391a3a983a873)) = box12134_2_gram119_run0 := by decide +kernel

private theorem box12134_2_gram119_run : box12134_2_gram118_left.bind (run row12134Orientation.signs 12 0x874181748493874384a174a143a1a19487a391a3a983a873) = box12134_2_gram119_run0 :=
  box12134_2_gram119_run0_eq

def box12134_2_gram119 : Tree 12 := .close 12 0x874181748493874384a174a143a1a19487a391a3a983a873
private theorem box12134_2_gram119_checked : box12134_2_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram118_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram119_run (by decide +kernel)

private def box12134_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram118_right.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081a871a89087a390a3a073a8719031a890a19490a3a093918370838173a073708187a38173a89087a390a3a0739031a89090a3918370838173a073708187a3a093))).map Grid.toRows)
private def box12134_2_gram120_run0 : Option (Grid 12) := box12134_2_gram120_run0Rows.map Grid.ofRows
private theorem box12134_2_gram120_run0_eq : (box12134_2_gram118_right.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081a871a89087a390a3a073a8719031a890a19490a3a093918370838173a073708187a38173a89087a390a3a0739031a89090a3918370838173a073708187a3a093)) = box12134_2_gram120_run0 := by decide +kernel

private def box12134_2_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram120_run0.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081))).map Grid.toRows)
private def box12134_2_gram120_run32 : Option (Grid 12) := box12134_2_gram120_run32Rows.map Grid.ofRows
private theorem box12134_2_gram120_run32_eq : (box12134_2_gram120_run0.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081)) = box12134_2_gram120_run32 := by decide +kernel

private def box12134_2_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram120_run32.bind (run row12134Orientation.signs 3 0x874184a77194))).map Grid.toRows)
private def box12134_2_gram120_run64 : Option (Grid 12) := box12134_2_gram120_run64Rows.map Grid.ofRows
private theorem box12134_2_gram120_run64_eq : (box12134_2_gram120_run32.bind (run row12134Orientation.signs 3 0x874184a77194)) = box12134_2_gram120_run64 := by decide +kernel

private theorem box12134_2_gram120_run : box12134_2_gram118_right.bind (run row12134Orientation.signs 67 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081a871a89087a390a3a073a8719031a890a19490a3a093918370838173a073708187a38173a89087a390a3a0739031a89090a3918370838173a073708187a3a093) = box12134_2_gram120_run64 :=
  run_from_eq row12134Orientation.signs 32 35 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081a871a89087a390a3a073a8719031a890a19490a3a093918370838173a073708187a38173a89087a390a3a0739031a89090a3918370838173a073708187a3a093 box12134_2_gram120_run0_eq (run_from_eq row12134Orientation.signs 32 3 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081 box12134_2_gram120_run32_eq (box12134_2_gram120_run64_eq))

def box12134_2_gram120 : Tree 12 := .close 67 0x874184a771948174849397839183817387a143a1a8718741a89097baa19487a390a38493a98391838173a07343a1a8719031a890a19487a390a3a983918370838173a0737081a871a89087a390a3a073a8719031a890a19490a3a093918370838173a073708187a38173a89087a390a3a0739031a89090a3918370838173a073708187a3a093
private theorem box12134_2_gram120_checked : box12134_2_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram118_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram120_run (by decide +kernel)

def box12134_2_gram118 : Tree 12 := .split 2 0x81939031 3 10 (-157610525625456) box12134_2_gram119 box12134_2_gram120
private theorem box12134_2_gram118_checked : box12134_2_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram118_run box12134_2_gram118_left_eq box12134_2_gram118_right_eq box12134_2_gram119_checked box12134_2_gram120_checked

private def box12134_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram117_right.bind (run row12134Orientation.signs 9 0x53a775a9539895839741973153a9539891a3))).map Grid.toRows)
private def box12134_2_gram121_run0 : Option (Grid 12) := box12134_2_gram121_run0Rows.map Grid.ofRows
private theorem box12134_2_gram121_run0_eq : (box12134_2_gram117_right.bind (run row12134Orientation.signs 9 0x53a775a9539895839741973153a9539891a3)) = box12134_2_gram121_run0 := by decide +kernel

private theorem box12134_2_gram121_run : box12134_2_gram117_right.bind (run row12134Orientation.signs 9 0x53a775a9539895839741973153a9539891a3) = box12134_2_gram121_run0 :=
  box12134_2_gram121_run0_eq

def box12134_2_gram121 : Tree 12 := .close 9 0x53a775a9539895839741973153a9539891a3
private theorem box12134_2_gram121_checked : box12134_2_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram117_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram121_run (by decide +kernel)

def box12134_2_gram117 : Tree 12 := .split 2 0x91a4a894 3 9 (157610525625455) box12134_2_gram118 box12134_2_gram121
private theorem box12134_2_gram117_checked : box12134_2_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram117_run box12134_2_gram117_left_eq box12134_2_gram117_right_eq box12134_2_gram118_checked box12134_2_gram121_checked

def box12134_2_gram89 : Tree 12 := .split 1 0x43a7 9 10 (110324860391599) box12134_2_gram90 box12134_2_gram117
theorem box12134_2_gram89_checked : box12134_2_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram89_run box12134_2_gram89_left_eq box12134_2_gram89_right_eq box12134_2_gram90_checked box12134_2_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
