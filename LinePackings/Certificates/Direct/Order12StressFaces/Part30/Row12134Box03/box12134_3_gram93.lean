module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.Bounds

/-! # Gram checks for row 12134 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram92_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_3_gram93_run0 : Option (Grid 12) := box12134_3_gram93_run0Rows.map Grid.ofRows
private theorem box12134_3_gram93_run0_eq : (box12134_3_gram92_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_3_gram93_run0 := by decide +kernel

private theorem box12134_3_gram93_run : box12134_3_gram92_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_3_gram93_run0 :=
  box12134_3_gram93_run0_eq

private def box12134_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram93_run0 0 0 9 10 (111046945961443) false).map Grid.toRows)
private def box12134_3_gram93_left : Option (Grid 12) := box12134_3_gram93_leftRows.map Grid.ofRows
private theorem box12134_3_gram93_left_eq : splitChild? row12134Orientation.signs box12134_3_gram93_run0 0 0 9 10 (111046945961443) false = box12134_3_gram93_left := by decide +kernel

private def box12134_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram93_run0 0 0 9 10 (111046945961443) true).map Grid.toRows)
private def box12134_3_gram93_right : Option (Grid 12) := box12134_3_gram93_rightRows.map Grid.ofRows
private theorem box12134_3_gram93_right_eq : splitChild? row12134Orientation.signs box12134_3_gram93_run0 0 0 9 10 (111046945961443) true = box12134_3_gram93_right := by decide +kernel

private def box12134_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram93_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_3_gram94_run0 : Option (Grid 12) := box12134_3_gram94_run0Rows.map Grid.ofRows
private theorem box12134_3_gram94_run0_eq : (box12134_3_gram93_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_3_gram94_run0 := by decide +kernel

private theorem box12134_3_gram94_run : box12134_3_gram93_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_3_gram94_run0 :=
  box12134_3_gram94_run0_eq

private def box12134_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram94_run0 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram94_left : Option (Grid 12) := box12134_3_gram94_leftRows.map Grid.ofRows
private theorem box12134_3_gram94_left_eq : splitChild? row12134Orientation.signs box12134_3_gram94_run0 0 0 3 9 (158156286363844) false = box12134_3_gram94_left := by decide +kernel

private def box12134_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram94_run0 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram94_right : Option (Grid 12) := box12134_3_gram94_rightRows.map Grid.ofRows
private theorem box12134_3_gram94_right_eq : splitChild? row12134Orientation.signs box12134_3_gram94_run0 0 0 3 9 (158156286363844) true = box12134_3_gram94_right := by decide +kernel

private theorem box12134_3_gram95_run : box12134_3_gram94_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram94_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram94_left

private def box12134_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram94_left 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box12134_3_gram95_left : Option (Grid 12) := box12134_3_gram95_leftRows.map Grid.ofRows
private theorem box12134_3_gram95_left_eq : splitChild? row12134Orientation.signs box12134_3_gram94_left 0 0 3 10 (-158156286363845) false = box12134_3_gram95_left := by decide +kernel

private def box12134_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram94_left 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box12134_3_gram95_right : Option (Grid 12) := box12134_3_gram95_rightRows.map Grid.ofRows
private theorem box12134_3_gram95_right_eq : splitChild? row12134Orientation.signs box12134_3_gram94_left 0 0 3 10 (-158156286363845) true = box12134_3_gram95_right := by decide +kernel

private def box12134_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram95_left.bind (run row12134Orientation.signs 9 0x97419783918381738743849343a787a3a873))).map Grid.toRows)
private def box12134_3_gram96_run0 : Option (Grid 12) := box12134_3_gram96_run0Rows.map Grid.ofRows
private theorem box12134_3_gram96_run0_eq : (box12134_3_gram95_left.bind (run row12134Orientation.signs 9 0x97419783918381738743849343a787a3a873)) = box12134_3_gram96_run0 := by decide +kernel

private theorem box12134_3_gram96_run : box12134_3_gram95_left.bind (run row12134Orientation.signs 9 0x97419783918381738743849343a787a3a873) = box12134_3_gram96_run0 :=
  box12134_3_gram96_run0_eq

def box12134_3_gram96 : Tree 12 := .close 9 0x97419783918381738743849343a787a3a873
private theorem box12134_3_gram96_checked : box12134_3_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram95_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram96_run (by decide +kernel)

private def box12134_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram95_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_3_gram97_run0 : Option (Grid 12) := box12134_3_gram97_run0Rows.map Grid.ofRows
private theorem box12134_3_gram97_run0_eq : (box12134_3_gram95_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_3_gram97_run0 := by decide +kernel

private theorem box12134_3_gram97_run : box12134_3_gram95_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_3_gram97_run0 :=
  box12134_3_gram97_run0_eq

private def box12134_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram97_run0 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram97_left : Option (Grid 12) := box12134_3_gram97_leftRows.map Grid.ofRows
private theorem box12134_3_gram97_left_eq : splitChild? row12134Orientation.signs box12134_3_gram97_run0 0 0 9 10 (63937605559042) false = box12134_3_gram97_left := by decide +kernel

private def box12134_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram97_run0 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram97_right : Option (Grid 12) := box12134_3_gram97_rightRows.map Grid.ofRows
private theorem box12134_3_gram97_right_eq : splitChild? row12134Orientation.signs box12134_3_gram97_run0 0 0 9 10 (63937605559042) true = box12134_3_gram97_right := by decide +kernel

private def box12134_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram97_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_3_gram98_run0 : Option (Grid 12) := box12134_3_gram98_run0Rows.map Grid.ofRows
private theorem box12134_3_gram98_run0_eq : (box12134_3_gram97_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4)) = box12134_3_gram98_run0 := by decide +kernel

private theorem box12134_3_gram98_run : box12134_3_gram97_left.bind (run row12134Orientation.signs 5 0xb4a943a9a9b4b4a997a4) = box12134_3_gram98_run0 :=
  box12134_3_gram98_run0_eq

private def box12134_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram98_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram98_left : Option (Grid 12) := box12134_3_gram98_leftRows.map Grid.ofRows
private theorem box12134_3_gram98_left_eq : splitChild? row12134Orientation.signs box12134_3_gram98_run0 0 0 3 9 (134601616162643) false = box12134_3_gram98_left := by decide +kernel

private def box12134_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram98_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram98_right : Option (Grid 12) := box12134_3_gram98_rightRows.map Grid.ofRows
private theorem box12134_3_gram98_right_eq : splitChild? row12134Orientation.signs box12134_3_gram98_run0 0 0 3 9 (134601616162643) true = box12134_3_gram98_right := by decide +kernel

private def box12134_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram98_left.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193))).map Grid.toRows)
private def box12134_3_gram99_run0 : Option (Grid 12) := box12134_3_gram99_run0Rows.map Grid.ofRows
private theorem box12134_3_gram99_run0_eq : (box12134_3_gram98_left.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193)) = box12134_3_gram99_run0 := by decide +kernel

private theorem box12134_3_gram99_run : box12134_3_gram98_left.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193) = box12134_3_gram99_run0 :=
  box12134_3_gram99_run0_eq

def box12134_3_gram99 : Tree 12 := .close 8 0x3194917497a39783874143a984938193
private theorem box12134_3_gram99_checked : box12134_3_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram99_run (by decide +kernel)

private def box12134_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram98_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193))).map Grid.toRows)
private def box12134_3_gram100_run0 : Option (Grid 12) := box12134_3_gram100_run0Rows.map Grid.ofRows
private theorem box12134_3_gram100_run0_eq : (box12134_3_gram98_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193)) = box12134_3_gram100_run0 := by decide +kernel

private theorem box12134_3_gram100_run : box12134_3_gram98_right.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a9a9b484938193) = box12134_3_gram100_run0 :=
  box12134_3_gram100_run0_eq

def box12134_3_gram100 : Tree 12 := .close 9 0x3194917497a39783874143a9a9b484938193
private theorem box12134_3_gram100_checked : box12134_3_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram100_run (by decide +kernel)

def box12134_3_gram98 : Tree 12 := .split 5 0xb4a943a9a9b4b4a997a4 3 9 (134601616162643) box12134_3_gram99 box12134_3_gram100
private theorem box12134_3_gram98_checked : box12134_3_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram98_run box12134_3_gram98_left_eq box12134_3_gram98_right_eq box12134_3_gram99_checked box12134_3_gram100_checked

private def box12134_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram97_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_3_gram101_run0 : Option (Grid 12) := box12134_3_gram101_run0Rows.map Grid.ofRows
private theorem box12134_3_gram101_run0_eq : (box12134_3_gram97_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_3_gram101_run0 := by decide +kernel

private theorem box12134_3_gram101_run : box12134_3_gram97_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_3_gram101_run0 :=
  box12134_3_gram101_run0_eq

private def box12134_3_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram101_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram101_left : Option (Grid 12) := box12134_3_gram101_leftRows.map Grid.ofRows
private theorem box12134_3_gram101_left_eq : splitChild? row12134Orientation.signs box12134_3_gram101_run0 0 0 3 9 (134601616162643) false = box12134_3_gram101_left := by decide +kernel

private def box12134_3_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram101_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram101_right : Option (Grid 12) := box12134_3_gram101_rightRows.map Grid.ofRows
private theorem box12134_3_gram101_right_eq : splitChild? row12134Orientation.signs box12134_3_gram101_run0 0 0 3 9 (134601616162643) true = box12134_3_gram101_right := by decide +kernel

private def box12134_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram101_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram102_run0 : Option (Grid 12) := box12134_3_gram102_run0Rows.map Grid.ofRows
private theorem box12134_3_gram102_run0_eq : (box12134_3_gram101_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram102_run0 := by decide +kernel

private theorem box12134_3_gram102_run : box12134_3_gram101_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram102_run0 :=
  box12134_3_gram102_run0_eq

private def box12134_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram102_run0 0 0 3 10 (-134601616162645) false).map Grid.toRows)
private def box12134_3_gram102_left : Option (Grid 12) := box12134_3_gram102_leftRows.map Grid.ofRows
private theorem box12134_3_gram102_left_eq : splitChild? row12134Orientation.signs box12134_3_gram102_run0 0 0 3 10 (-134601616162645) false = box12134_3_gram102_left := by decide +kernel

private def box12134_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram102_run0 0 0 3 10 (-134601616162645) true).map Grid.toRows)
private def box12134_3_gram102_right : Option (Grid 12) := box12134_3_gram102_rightRows.map Grid.ofRows
private theorem box12134_3_gram102_right_eq : splitChild? row12134Orientation.signs box12134_3_gram102_run0 0 0 3 10 (-134601616162645) true = box12134_3_gram102_right := by decide +kernel

private def box12134_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram102_left.bind (run row12134Orientation.signs 11 0xb1a7b794b194a194917497839183817387a3a893a873))).map Grid.toRows)
private def box12134_3_gram103_run0 : Option (Grid 12) := box12134_3_gram103_run0Rows.map Grid.ofRows
private theorem box12134_3_gram103_run0_eq : (box12134_3_gram102_left.bind (run row12134Orientation.signs 11 0xb1a7b794b194a194917497839183817387a3a893a873)) = box12134_3_gram103_run0 := by decide +kernel

private theorem box12134_3_gram103_run : box12134_3_gram102_left.bind (run row12134Orientation.signs 11 0xb1a7b794b194a194917497839183817387a3a893a873) = box12134_3_gram103_run0 :=
  box12134_3_gram103_run0_eq

def box12134_3_gram103 : Tree 12 := .close 11 0xb1a7b794b194a194917497839183817387a3a893a873
private theorem box12134_3_gram103_checked : box12134_3_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram103_run (by decide +kernel)

private def box12134_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram102_right.bind (run row12134Orientation.signs 13 0x97839741874197bab7947194849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_3_gram104_run0 : Option (Grid 12) := box12134_3_gram104_run0Rows.map Grid.ofRows
private theorem box12134_3_gram104_run0_eq : (box12134_3_gram102_right.bind (run row12134Orientation.signs 13 0x97839741874197bab7947194849397839183817343a787a3a893)) = box12134_3_gram104_run0 := by decide +kernel

private theorem box12134_3_gram104_run : box12134_3_gram102_right.bind (run row12134Orientation.signs 13 0x97839741874197bab7947194849397839183817343a787a3a893) = box12134_3_gram104_run0 :=
  box12134_3_gram104_run0_eq

def box12134_3_gram104 : Tree 12 := .close 13 0x97839741874197bab7947194849397839183817343a787a3a893
private theorem box12134_3_gram104_checked : box12134_3_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram104_run (by decide +kernel)

def box12134_3_gram102 : Tree 12 := .split 1 0x8193 3 10 (-134601616162645) box12134_3_gram103 box12134_3_gram104
private theorem box12134_3_gram102_checked : box12134_3_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram101_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram102_run box12134_3_gram102_left_eq box12134_3_gram102_right_eq box12134_3_gram103_checked box12134_3_gram104_checked

private def box12134_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram101_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram105_run0 : Option (Grid 12) := box12134_3_gram105_run0Rows.map Grid.ofRows
private theorem box12134_3_gram105_run0_eq : (box12134_3_gram101_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram105_run0 := by decide +kernel

private theorem box12134_3_gram105_run : box12134_3_gram101_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram105_run0 :=
  box12134_3_gram105_run0_eq

private def box12134_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram105_run0 0 0 3 10 (-134601616162645) false).map Grid.toRows)
private def box12134_3_gram105_left : Option (Grid 12) := box12134_3_gram105_leftRows.map Grid.ofRows
private theorem box12134_3_gram105_left_eq : splitChild? row12134Orientation.signs box12134_3_gram105_run0 0 0 3 10 (-134601616162645) false = box12134_3_gram105_left := by decide +kernel

private def box12134_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram105_run0 0 0 3 10 (-134601616162645) true).map Grid.toRows)
private def box12134_3_gram105_right : Option (Grid 12) := box12134_3_gram105_rightRows.map Grid.ofRows
private theorem box12134_3_gram105_right_eq : splitChild? row12134Orientation.signs box12134_3_gram105_run0 0 0 3 10 (-134601616162645) true = box12134_3_gram105_right := by decide +kernel

private def box12134_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram105_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3))).map Grid.toRows)
private def box12134_3_gram106_run0 : Option (Grid 12) := box12134_3_gram106_run0Rows.map Grid.ofRows
private theorem box12134_3_gram106_run0_eq : (box12134_3_gram105_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3)) = box12134_3_gram106_run0 := by decide +kernel

private theorem box12134_3_gram106_run : box12134_3_gram105_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3) = box12134_3_gram106_run0 :=
  box12134_3_gram106_run0_eq

def box12134_3_gram106 : Tree 12 := .close 6 0x817484938173847143a787a3
private theorem box12134_3_gram106_checked : box12134_3_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram106_run (by decide +kernel)

private def box12134_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram105_right.bind (run row12134Orientation.signs 4 0x30414398847187a3))).map Grid.toRows)
private def box12134_3_gram107_run0 : Option (Grid 12) := box12134_3_gram107_run0Rows.map Grid.ofRows
private theorem box12134_3_gram107_run0_eq : (box12134_3_gram105_right.bind (run row12134Orientation.signs 4 0x30414398847187a3)) = box12134_3_gram107_run0 := by decide +kernel

private theorem box12134_3_gram107_run : box12134_3_gram105_right.bind (run row12134Orientation.signs 4 0x30414398847187a3) = box12134_3_gram107_run0 :=
  box12134_3_gram107_run0_eq

def box12134_3_gram107 : Tree 12 := .close 4 0x30414398847187a3
private theorem box12134_3_gram107_checked : box12134_3_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram107_run (by decide +kernel)

def box12134_3_gram105 : Tree 12 := .split 1 0x8193 3 10 (-134601616162645) box12134_3_gram106 box12134_3_gram107
private theorem box12134_3_gram105_checked : box12134_3_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram101_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram105_run box12134_3_gram105_left_eq box12134_3_gram105_right_eq box12134_3_gram106_checked box12134_3_gram107_checked

def box12134_3_gram101 : Tree 12 := .split 1 0xb4a9 3 9 (134601616162643) box12134_3_gram102 box12134_3_gram105
private theorem box12134_3_gram101_checked : box12134_3_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram101_run box12134_3_gram101_left_eq box12134_3_gram101_right_eq box12134_3_gram102_checked box12134_3_gram105_checked

def box12134_3_gram97 : Tree 12 := .split 1 0x87a3 9 10 (63937605559042) box12134_3_gram98 box12134_3_gram101
private theorem box12134_3_gram97_checked : box12134_3_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram95_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram97_run box12134_3_gram97_left_eq box12134_3_gram97_right_eq box12134_3_gram98_checked box12134_3_gram101_checked

def box12134_3_gram95 : Tree 12 := .split 0 0x0 3 10 (-158156286363845) box12134_3_gram96 box12134_3_gram97
private theorem box12134_3_gram95_checked : box12134_3_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram95_run box12134_3_gram95_left_eq box12134_3_gram95_right_eq box12134_3_gram96_checked box12134_3_gram97_checked

private def box12134_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram94_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_3_gram108_run0 : Option (Grid 12) := box12134_3_gram108_run0Rows.map Grid.ofRows
private theorem box12134_3_gram108_run0_eq : (box12134_3_gram94_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_3_gram108_run0 := by decide +kernel

private theorem box12134_3_gram108_run : box12134_3_gram94_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_3_gram108_run0 :=
  box12134_3_gram108_run0_eq

private def box12134_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram108_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box12134_3_gram108_left : Option (Grid 12) := box12134_3_gram108_leftRows.map Grid.ofRows
private theorem box12134_3_gram108_left_eq : splitChild? row12134Orientation.signs box12134_3_gram108_run0 0 0 3 10 (-158156286363845) false = box12134_3_gram108_left := by decide +kernel

private def box12134_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram108_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box12134_3_gram108_right : Option (Grid 12) := box12134_3_gram108_rightRows.map Grid.ofRows
private theorem box12134_3_gram108_right_eq : splitChild? row12134Orientation.signs box12134_3_gram108_run0 0 0 3 10 (-158156286363845) true = box12134_3_gram108_right := by decide +kernel

private def box12134_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873))).map Grid.toRows)
private def box12134_3_gram109_run0 : Option (Grid 12) := box12134_3_gram109_run0Rows.map Grid.ofRows
private theorem box12134_3_gram109_run0_eq : (box12134_3_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873)) = box12134_3_gram109_run0 := by decide +kernel

private theorem box12134_3_gram109_run : box12134_3_gram108_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873) = box12134_3_gram109_run0 :=
  box12134_3_gram109_run0_eq

def box12134_3_gram109 : Tree 12 := .close 5 0x4398847143a787a3a873
private theorem box12134_3_gram109_checked : box12134_3_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram109_run (by decide +kernel)

private def box12134_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram108_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_3_gram110_run0 : Option (Grid 12) := box12134_3_gram110_run0Rows.map Grid.ofRows
private theorem box12134_3_gram110_run0_eq : (box12134_3_gram108_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_3_gram110_run0 := by decide +kernel

private theorem box12134_3_gram110_run : box12134_3_gram108_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_3_gram110_run0 :=
  box12134_3_gram110_run0_eq

private def box12134_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram110_run0 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram110_left : Option (Grid 12) := box12134_3_gram110_leftRows.map Grid.ofRows
private theorem box12134_3_gram110_left_eq : splitChild? row12134Orientation.signs box12134_3_gram110_run0 0 0 9 10 (63937605559042) false = box12134_3_gram110_left := by decide +kernel

private def box12134_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram110_run0 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram110_right : Option (Grid 12) := box12134_3_gram110_rightRows.map Grid.ofRows
private theorem box12134_3_gram110_right_eq : splitChild? row12134Orientation.signs box12134_3_gram110_run0 0 0 9 10 (63937605559042) true = box12134_3_gram110_right := by decide +kernel

private def box12134_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram110_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9))).map Grid.toRows)
private def box12134_3_gram111_run0 : Option (Grid 12) := box12134_3_gram111_run0Rows.map Grid.ofRows
private theorem box12134_3_gram111_run0_eq : (box12134_3_gram110_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9)) = box12134_3_gram111_run0 := by decide +kernel

private theorem box12134_3_gram111_run : box12134_3_gram110_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9) = box12134_3_gram111_run0 :=
  box12134_3_gram111_run0_eq

private def box12134_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram111_run0 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram111_left : Option (Grid 12) := box12134_3_gram111_leftRows.map Grid.ofRows
private theorem box12134_3_gram111_left_eq : splitChild? row12134Orientation.signs box12134_3_gram111_run0 0 0 3 9 (181710956565044) false = box12134_3_gram111_left := by decide +kernel

private def box12134_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram111_run0 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram111_right : Option (Grid 12) := box12134_3_gram111_rightRows.map Grid.ofRows
private theorem box12134_3_gram111_right_eq : splitChild? row12134Orientation.signs box12134_3_gram111_run0 0 0 3 9 (181710956565044) true = box12134_3_gram111_right := by decide +kernel

private def box12134_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram111_left.bind (run row12134Orientation.signs 4 0x3041439884718193))).map Grid.toRows)
private def box12134_3_gram112_run0 : Option (Grid 12) := box12134_3_gram112_run0Rows.map Grid.ofRows
private theorem box12134_3_gram112_run0_eq : (box12134_3_gram111_left.bind (run row12134Orientation.signs 4 0x3041439884718193)) = box12134_3_gram112_run0 := by decide +kernel

private theorem box12134_3_gram112_run : box12134_3_gram111_left.bind (run row12134Orientation.signs 4 0x3041439884718193) = box12134_3_gram112_run0 :=
  box12134_3_gram112_run0_eq

def box12134_3_gram112 : Tree 12 := .close 4 0x3041439884718193
private theorem box12134_3_gram112_checked : box12134_3_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram112_run (by decide +kernel)

private def box12134_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram111_right.bind (run row12134Orientation.signs 10 0x91a7a1949174978397418731a9b4819397839183))).map Grid.toRows)
private def box12134_3_gram113_run0 : Option (Grid 12) := box12134_3_gram113_run0Rows.map Grid.ofRows
private theorem box12134_3_gram113_run0_eq : (box12134_3_gram111_right.bind (run row12134Orientation.signs 10 0x91a7a1949174978397418731a9b4819397839183)) = box12134_3_gram113_run0 := by decide +kernel

private theorem box12134_3_gram113_run : box12134_3_gram111_right.bind (run row12134Orientation.signs 10 0x91a7a1949174978397418731a9b4819397839183) = box12134_3_gram113_run0 :=
  box12134_3_gram113_run0_eq

def box12134_3_gram113 : Tree 12 := .close 10 0x91a7a1949174978397418731a9b4819397839183
private theorem box12134_3_gram113_checked : box12134_3_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram113_run (by decide +kernel)

def box12134_3_gram111 : Tree 12 := .split 3 0xb4a9a9b4b4a9 3 9 (181710956565044) box12134_3_gram112 box12134_3_gram113
private theorem box12134_3_gram111_checked : box12134_3_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram111_run box12134_3_gram111_left_eq box12134_3_gram111_right_eq box12134_3_gram112_checked box12134_3_gram113_checked

private def box12134_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_3_gram114_run0 : Option (Grid 12) := box12134_3_gram114_run0Rows.map Grid.ofRows
private theorem box12134_3_gram114_run0_eq : (box12134_3_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_3_gram114_run0 := by decide +kernel

private theorem box12134_3_gram114_run : box12134_3_gram110_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_3_gram114_run0 :=
  box12134_3_gram114_run0_eq

private def box12134_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram114_run0 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram114_left : Option (Grid 12) := box12134_3_gram114_leftRows.map Grid.ofRows
private theorem box12134_3_gram114_left_eq : splitChild? row12134Orientation.signs box12134_3_gram114_run0 0 0 3 9 (181710956565044) false = box12134_3_gram114_left := by decide +kernel

private def box12134_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram114_run0 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram114_right : Option (Grid 12) := box12134_3_gram114_rightRows.map Grid.ofRows
private theorem box12134_3_gram114_right_eq : splitChild? row12134Orientation.signs box12134_3_gram114_run0 0 0 3 9 (181710956565044) true = box12134_3_gram114_right := by decide +kernel

private def box12134_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193))).map Grid.toRows)
private def box12134_3_gram115_run0 : Option (Grid 12) := box12134_3_gram115_run0Rows.map Grid.ofRows
private theorem box12134_3_gram115_run0_eq : (box12134_3_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193)) = box12134_3_gram115_run0 := by decide +kernel

private theorem box12134_3_gram115_run : box12134_3_gram114_left.bind (run row12134Orientation.signs 4 0x3041439884718193) = box12134_3_gram115_run0 :=
  box12134_3_gram115_run0_eq

def box12134_3_gram115 : Tree 12 := .close 4 0x3041439884718193
private theorem box12134_3_gram115_checked : box12134_3_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram115_run (by decide +kernel)

private def box12134_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram114_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183))).map Grid.toRows)
private def box12134_3_gram116_run0 : Option (Grid 12) := box12134_3_gram116_run0Rows.map Grid.ofRows
private theorem box12134_3_gram116_run0_eq : (box12134_3_gram114_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183)) = box12134_3_gram116_run0 := by decide +kernel

private theorem box12134_3_gram116_run : box12134_3_gram114_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183) = box12134_3_gram116_run0 :=
  box12134_3_gram116_run0_eq

def box12134_3_gram116 : Tree 12 := .close 12 0x43104398409890a490a3a073708184714031439881939183
private theorem box12134_3_gram116_checked : box12134_3_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram116_run (by decide +kernel)

def box12134_3_gram114 : Tree 12 := .split 2 0x84b9b4a9 3 9 (181710956565044) box12134_3_gram115 box12134_3_gram116
private theorem box12134_3_gram114_checked : box12134_3_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram114_run box12134_3_gram114_left_eq box12134_3_gram114_right_eq box12134_3_gram115_checked box12134_3_gram116_checked

def box12134_3_gram110 : Tree 12 := .split 1 0x87a3 9 10 (63937605559042) box12134_3_gram111 box12134_3_gram114
private theorem box12134_3_gram110_checked : box12134_3_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram108_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram110_run box12134_3_gram110_left_eq box12134_3_gram110_right_eq box12134_3_gram111_checked box12134_3_gram114_checked

def box12134_3_gram108 : Tree 12 := .split 2 0x81939183 3 10 (-158156286363845) box12134_3_gram109 box12134_3_gram110
private theorem box12134_3_gram108_checked : box12134_3_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram108_run box12134_3_gram108_left_eq box12134_3_gram108_right_eq box12134_3_gram109_checked box12134_3_gram110_checked

def box12134_3_gram94 : Tree 12 := .split 1 0x97a4 3 9 (158156286363844) box12134_3_gram95 box12134_3_gram108
private theorem box12134_3_gram94_checked : box12134_3_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram94_run box12134_3_gram94_left_eq box12134_3_gram94_right_eq box12134_3_gram95_checked box12134_3_gram108_checked

private def box12134_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram93_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_3_gram117_run0 : Option (Grid 12) := box12134_3_gram117_run0Rows.map Grid.ofRows
private theorem box12134_3_gram117_run0_eq : (box12134_3_gram93_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_3_gram117_run0 := by decide +kernel

private theorem box12134_3_gram117_run : box12134_3_gram93_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_3_gram117_run0 :=
  box12134_3_gram117_run0_eq

private def box12134_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram117_run0 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram117_left : Option (Grid 12) := box12134_3_gram117_leftRows.map Grid.ofRows
private theorem box12134_3_gram117_left_eq : splitChild? row12134Orientation.signs box12134_3_gram117_run0 0 0 3 9 (158156286363844) false = box12134_3_gram117_left := by decide +kernel

private def box12134_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram117_run0 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram117_right : Option (Grid 12) := box12134_3_gram117_rightRows.map Grid.ofRows
private theorem box12134_3_gram117_right_eq : splitChild? row12134Orientation.signs box12134_3_gram117_run0 0 0 3 9 (158156286363844) true = box12134_3_gram117_right := by decide +kernel

private def box12134_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram117_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram118_run0 : Option (Grid 12) := box12134_3_gram118_run0Rows.map Grid.ofRows
private theorem box12134_3_gram118_run0_eq : (box12134_3_gram117_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram118_run0 := by decide +kernel

private theorem box12134_3_gram118_run : box12134_3_gram117_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram118_run0 :=
  box12134_3_gram118_run0_eq

private def box12134_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram118_run0 0 0 9 10 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram118_left : Option (Grid 12) := box12134_3_gram118_leftRows.map Grid.ofRows
private theorem box12134_3_gram118_left_eq : splitChild? row12134Orientation.signs box12134_3_gram118_run0 0 0 9 10 (158156286363844) false = box12134_3_gram118_left := by decide +kernel

private def box12134_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram118_run0 0 0 9 10 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram118_right : Option (Grid 12) := box12134_3_gram118_rightRows.map Grid.ofRows
private theorem box12134_3_gram118_right_eq : splitChild? row12134Orientation.signs box12134_3_gram118_run0 0 0 9 10 (158156286363844) true = box12134_3_gram118_right := by decide +kernel

private def box12134_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram118_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_3_gram119_run0 : Option (Grid 12) := box12134_3_gram119_run0Rows.map Grid.ofRows
private theorem box12134_3_gram119_run0_eq : (box12134_3_gram118_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_3_gram119_run0 := by decide +kernel

private theorem box12134_3_gram119_run : box12134_3_gram118_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_3_gram119_run0 :=
  box12134_3_gram119_run0_eq

private def box12134_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram119_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box12134_3_gram119_left : Option (Grid 12) := box12134_3_gram119_leftRows.map Grid.ofRows
private theorem box12134_3_gram119_left_eq : splitChild? row12134Orientation.signs box12134_3_gram119_run0 0 0 3 10 (-158156286363845) false = box12134_3_gram119_left := by decide +kernel

private def box12134_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram119_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box12134_3_gram119_right : Option (Grid 12) := box12134_3_gram119_rightRows.map Grid.ofRows
private theorem box12134_3_gram119_right_eq : splitChild? row12134Orientation.signs box12134_3_gram119_run0 0 0 3 10 (-158156286363845) true = box12134_3_gram119_right := by decide +kernel

private def box12134_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram119_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873))).map Grid.toRows)
private def box12134_3_gram120_run0 : Option (Grid 12) := box12134_3_gram120_run0Rows.map Grid.ofRows
private theorem box12134_3_gram120_run0_eq : (box12134_3_gram119_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873)) = box12134_3_gram120_run0 := by decide +kernel

private theorem box12134_3_gram120_run : box12134_3_gram119_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873) = box12134_3_gram120_run0 :=
  box12134_3_gram120_run0_eq

def box12134_3_gram120 : Tree 12 := .close 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873
private theorem box12134_3_gram120_checked : box12134_3_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram120_run (by decide +kernel)

private def box12134_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram119_right.bind (run row12134Orientation.signs 32 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a391838173a0737081a871a89087a390a3a093a073a8719031a890a19490a3918370838173a07387a39031a89090a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_3_gram121_run0 : Option (Grid 12) := box12134_3_gram121_run0Rows.map Grid.ofRows
private theorem box12134_3_gram121_run0_eq : (box12134_3_gram119_right.bind (run row12134Orientation.signs 32 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a391838173a0737081a871a89087a390a3a093a073a8719031a890a19490a3918370838173a07387a39031a89090a3a093918370838173a0737081903187a391a3)) = box12134_3_gram121_run0 := by decide +kernel

private def box12134_3_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram121_run0.bind (run row12134Orientation.signs 21 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a3))).map Grid.toRows)
private def box12134_3_gram121_run32 : Option (Grid 12) := box12134_3_gram121_run32Rows.map Grid.ofRows
private theorem box12134_3_gram121_run32_eq : (box12134_3_gram121_run0.bind (run row12134Orientation.signs 21 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a3)) = box12134_3_gram121_run32 := by decide +kernel

private theorem box12134_3_gram121_run : box12134_3_gram119_right.bind (run row12134Orientation.signs 53 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a391838173a0737081a871a89087a390a3a093a073a8719031a890a19490a3918370838173a07387a39031a89090a3a093918370838173a0737081903187a391a3) = box12134_3_gram121_run32 :=
  run_from_eq row12134Orientation.signs 32 21 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a391838173a0737081a871a89087a390a3a093a073a8719031a890a19490a3918370838173a07387a39031a89090a3a093918370838173a0737081903187a391a3 box12134_3_gram121_run0_eq (box12134_3_gram121_run32_eq)

def box12134_3_gram121 : Tree 12 := .close 53 0x81748493817387a143a1a87184718741a194719487a3849397839183817343a1a871a890a19487a390a391838173a0737081a871a89087a390a3a093a073a8719031a890a19490a3918370838173a07387a39031a89090a3a093918370838173a0737081903187a391a3
private theorem box12134_3_gram121_checked : box12134_3_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram121_run (by decide +kernel)

def box12134_3_gram119 : Tree 12 := .split 1 0x97ba 3 10 (-158156286363845) box12134_3_gram120 box12134_3_gram121
private theorem box12134_3_gram119_checked : box12134_3_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram118_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram119_run box12134_3_gram119_left_eq box12134_3_gram119_right_eq box12134_3_gram120_checked box12134_3_gram121_checked

private def box12134_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram118_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3))).map Grid.toRows)
private def box12134_3_gram122_run0 : Option (Grid 12) := box12134_3_gram122_run0Rows.map Grid.ofRows
private theorem box12134_3_gram122_run0_eq : (box12134_3_gram118_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3)) = box12134_3_gram122_run0 := by decide +kernel

private theorem box12134_3_gram122_run : box12134_3_gram118_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3) = box12134_3_gram122_run0 :=
  box12134_3_gram122_run0_eq

def box12134_3_gram122 : Tree 12 := .close 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3
private theorem box12134_3_gram122_checked : box12134_3_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram118_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram122_run (by decide +kernel)

def box12134_3_gram118 : Tree 12 := .split 1 0x8193 9 10 (158156286363844) box12134_3_gram119 box12134_3_gram122
private theorem box12134_3_gram118_checked : box12134_3_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram118_run box12134_3_gram118_left_eq box12134_3_gram118_right_eq box12134_3_gram119_checked box12134_3_gram122_checked

private def box12134_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram117_right.bind (run row12134Orientation.signs 6 0x53a775a997419731539891a3))).map Grid.toRows)
private def box12134_3_gram123_run0 : Option (Grid 12) := box12134_3_gram123_run0Rows.map Grid.ofRows
private theorem box12134_3_gram123_run0_eq : (box12134_3_gram117_right.bind (run row12134Orientation.signs 6 0x53a775a997419731539891a3)) = box12134_3_gram123_run0 := by decide +kernel

private theorem box12134_3_gram123_run : box12134_3_gram117_right.bind (run row12134Orientation.signs 6 0x53a775a997419731539891a3) = box12134_3_gram123_run0 :=
  box12134_3_gram123_run0_eq

def box12134_3_gram123 : Tree 12 := .close 6 0x53a775a997419731539891a3
private theorem box12134_3_gram123_checked : box12134_3_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram123_run (by decide +kernel)

def box12134_3_gram117 : Tree 12 := .split 2 0x91a4a894 3 9 (158156286363844) box12134_3_gram118 box12134_3_gram123
private theorem box12134_3_gram117_checked : box12134_3_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram117_run box12134_3_gram117_left_eq box12134_3_gram117_right_eq box12134_3_gram118_checked box12134_3_gram123_checked

def box12134_3_gram93 : Tree 12 := .split 1 0x43a7 9 10 (111046945961443) box12134_3_gram94 box12134_3_gram117
theorem box12134_3_gram93_checked : box12134_3_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram92_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram93_run box12134_3_gram93_left_eq box12134_3_gram93_right_eq box12134_3_gram94_checked box12134_3_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
