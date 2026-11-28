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
private theorem box12134_3_gram124_run : box12134_3_gram92_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram92_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram92_right

private def box12134_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram92_right 0 0 9 10 (111046945961443) false).map Grid.toRows)
private def box12134_3_gram124_left : Option (Grid 12) := box12134_3_gram124_leftRows.map Grid.ofRows
private theorem box12134_3_gram124_left_eq : splitChild? row12134Orientation.signs box12134_3_gram92_right 0 0 9 10 (111046945961443) false = box12134_3_gram124_left := by decide +kernel

private def box12134_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram92_right 0 0 9 10 (111046945961443) true).map Grid.toRows)
private def box12134_3_gram124_right : Option (Grid 12) := box12134_3_gram124_rightRows.map Grid.ofRows
private theorem box12134_3_gram124_right_eq : splitChild? row12134Orientation.signs box12134_3_gram92_right 0 0 9 10 (111046945961443) true = box12134_3_gram124_right := by decide +kernel

private def box12134_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram124_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_3_gram125_run0 : Option (Grid 12) := box12134_3_gram125_run0Rows.map Grid.ofRows
private theorem box12134_3_gram125_run0_eq : (box12134_3_gram124_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_3_gram125_run0 := by decide +kernel

private theorem box12134_3_gram125_run : box12134_3_gram124_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_3_gram125_run0 :=
  box12134_3_gram125_run0_eq

private def box12134_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram125_run0 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram125_left : Option (Grid 12) := box12134_3_gram125_leftRows.map Grid.ofRows
private theorem box12134_3_gram125_left_eq : splitChild? row12134Orientation.signs box12134_3_gram125_run0 0 0 3 9 (158156286363844) false = box12134_3_gram125_left := by decide +kernel

private def box12134_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram125_run0 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram125_right : Option (Grid 12) := box12134_3_gram125_rightRows.map Grid.ofRows
private theorem box12134_3_gram125_right_eq : splitChild? row12134Orientation.signs box12134_3_gram125_run0 0 0 3 9 (158156286363844) true = box12134_3_gram125_right := by decide +kernel

private theorem box12134_3_gram126_run : box12134_3_gram125_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram125_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram125_left

private def box12134_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram125_left 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram126_left : Option (Grid 12) := box12134_3_gram126_leftRows.map Grid.ofRows
private theorem box12134_3_gram126_left_eq : splitChild? row12134Orientation.signs box12134_3_gram125_left 0 0 3 10 (-63937605559043) false = box12134_3_gram126_left := by decide +kernel

private def box12134_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram125_left 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram126_right : Option (Grid 12) := box12134_3_gram126_rightRows.map Grid.ofRows
private theorem box12134_3_gram126_right_eq : splitChild? row12134Orientation.signs box12134_3_gram125_left 0 0 3 10 (-63937605559043) true = box12134_3_gram126_right := by decide +kernel

private theorem box12134_3_gram127_run : box12134_3_gram126_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram126_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram126_left

private def box12134_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram126_left 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram127_left : Option (Grid 12) := box12134_3_gram127_leftRows.map Grid.ofRows
private theorem box12134_3_gram127_left_eq : splitChild? row12134Orientation.signs box12134_3_gram126_left 0 0 9 10 (63937605559042) false = box12134_3_gram127_left := by decide +kernel

private def box12134_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram126_left 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram127_right : Option (Grid 12) := box12134_3_gram127_rightRows.map Grid.ofRows
private theorem box12134_3_gram127_right_eq : splitChild? row12134Orientation.signs box12134_3_gram126_left 0 0 9 10 (63937605559042) true = box12134_3_gram127_right := by decide +kernel

private def box12134_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram127_left.bind (run row12134Orientation.signs 32 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b4a9b3a9b3a7a9b4b1a4b794a19491748493978340318740431084b9b8a9b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_3_gram128_run0 : Option (Grid 12) := box12134_3_gram128_run0Rows.map Grid.ofRows
private theorem box12134_3_gram128_run0_eq : (box12134_3_gram127_left.bind (run row12134Orientation.signs 32 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b4a9b3a9b3a7a9b4b1a4b794a19491748493978340318740431084b9b8a9b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4a893)) = box12134_3_gram128_run0 := by decide +kernel

private def box12134_3_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram128_run0.bind (run row12134Orientation.signs 32 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b381939783))).map Grid.toRows)
private def box12134_3_gram128_run32 : Option (Grid 12) := box12134_3_gram128_run32Rows.map Grid.ofRows
private theorem box12134_3_gram128_run32_eq : (box12134_3_gram128_run0.bind (run row12134Orientation.signs 32 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b381939783)) = box12134_3_gram128_run32 := by decide +kernel

private theorem box12134_3_gram128_run : box12134_3_gram127_left.bind (run row12134Orientation.signs 64 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b4a9b3a9b3a7a9b4b1a4b794a19491748493978340318740431084b9b8a9b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4a893) = box12134_3_gram128_run32 :=
  run_from_eq row12134Orientation.signs 32 32 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b4a9b3a9b3a7a9b4b1a4b794a19491748493978340318740431084b9b8a9b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4a893 box12134_3_gram128_run0_eq (box12134_3_gram128_run32_eq)

def box12134_3_gram128 : Tree 12 := .close 64 0x31bab3a7a397a197b1a491a4a1949174a1b397a3b3a793a7a397a9b4b1a4b794a1949174a1b397838791b4a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b4a9b3a9b3a7a9b4b1a4b794a19491748493978340318740431084b9b8a9b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4a893
private theorem box12134_3_gram128_checked : box12134_3_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram127_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram128_run (by decide +kernel)

private def box12134_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram127_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_3_gram129_run0 : Option (Grid 12) := box12134_3_gram129_run0Rows.map Grid.ofRows
private theorem box12134_3_gram129_run0_eq : (box12134_3_gram127_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_3_gram129_run0 := by decide +kernel

private theorem box12134_3_gram129_run : box12134_3_gram127_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_3_gram129_run0 :=
  box12134_3_gram129_run0_eq

private def box12134_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram129_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram129_left : Option (Grid 12) := box12134_3_gram129_leftRows.map Grid.ofRows
private theorem box12134_3_gram129_left_eq : splitChild? row12134Orientation.signs box12134_3_gram129_run0 0 0 3 9 (134601616162643) false = box12134_3_gram129_left := by decide +kernel

private def box12134_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram129_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram129_right : Option (Grid 12) := box12134_3_gram129_rightRows.map Grid.ofRows
private theorem box12134_3_gram129_right_eq : splitChild? row12134Orientation.signs box12134_3_gram129_run0 0 0 3 9 (134601616162643) true = box12134_3_gram129_right := by decide +kernel

private def box12134_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram129_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram130_run0 : Option (Grid 12) := box12134_3_gram130_run0Rows.map Grid.ofRows
private theorem box12134_3_gram130_run0_eq : (box12134_3_gram129_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram130_run0 := by decide +kernel

private theorem box12134_3_gram130_run : box12134_3_gram129_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram130_run0 :=
  box12134_3_gram130_run0_eq

private def box12134_3_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram130_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram130_left : Option (Grid 12) := box12134_3_gram130_leftRows.map Grid.ofRows
private theorem box12134_3_gram130_left_eq : splitChild? row12134Orientation.signs box12134_3_gram130_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram130_left := by decide +kernel

private def box12134_3_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram130_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram130_right : Option (Grid 12) := box12134_3_gram130_rightRows.map Grid.ofRows
private theorem box12134_3_gram130_right_eq : splitChild? row12134Orientation.signs box12134_3_gram130_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram130_right := by decide +kernel

private def box12134_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram130_left.bind (run row12134Orientation.signs 16 0x304143b9b3a7b7949783879143919741917497bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_3_gram131_run0 : Option (Grid 12) := box12134_3_gram131_run0Rows.map Grid.ofRows
private theorem box12134_3_gram131_run0_eq : (box12134_3_gram130_left.bind (run row12134Orientation.signs 16 0x304143b9b3a7b7949783879143919741917497bab79497839183817387a3a893)) = box12134_3_gram131_run0 := by decide +kernel

private theorem box12134_3_gram131_run : box12134_3_gram130_left.bind (run row12134Orientation.signs 16 0x304143b9b3a7b7949783879143919741917497bab79497839183817387a3a893) = box12134_3_gram131_run0 :=
  box12134_3_gram131_run0_eq

def box12134_3_gram131 : Tree 12 := .close 16 0x304143b9b3a7b7949783879143919741917497bab79497839183817387a3a893
private theorem box12134_3_gram131_checked : box12134_3_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram130_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram131_run (by decide +kernel)

private def box12134_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram130_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_3_gram132_run0 : Option (Grid 12) := box12134_3_gram132_run0Rows.map Grid.ofRows
private theorem box12134_3_gram132_run0_eq : (box12134_3_gram130_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893)) = box12134_3_gram132_run0 := by decide +kernel

private theorem box12134_3_gram132_run : box12134_3_gram130_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893) = box12134_3_gram132_run0 :=
  box12134_3_gram132_run0_eq

def box12134_3_gram132 : Tree 12 := .close 9 0x304143b9b3a7b794b394978343a987a3a893
private theorem box12134_3_gram132_checked : box12134_3_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram130_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram132_run (by decide +kernel)

def box12134_3_gram130 : Tree 12 := .split 1 0x8193 3 10 (-87492275760244) box12134_3_gram131 box12134_3_gram132
private theorem box12134_3_gram130_checked : box12134_3_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram129_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram130_run box12134_3_gram130_left_eq box12134_3_gram130_right_eq box12134_3_gram131_checked box12134_3_gram132_checked

private def box12134_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram129_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_3_gram133_run0 : Option (Grid 12) := box12134_3_gram133_run0Rows.map Grid.ofRows
private theorem box12134_3_gram133_run0_eq : (box12134_3_gram129_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_3_gram133_run0 := by decide +kernel

private theorem box12134_3_gram133_run : box12134_3_gram129_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_3_gram133_run0 :=
  box12134_3_gram133_run0_eq

private def box12134_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram133_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram133_left : Option (Grid 12) := box12134_3_gram133_leftRows.map Grid.ofRows
private theorem box12134_3_gram133_left_eq : splitChild? row12134Orientation.signs box12134_3_gram133_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram133_left := by decide +kernel

private def box12134_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram133_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram133_right : Option (Grid 12) := box12134_3_gram133_rightRows.map Grid.ofRows
private theorem box12134_3_gram133_right_eq : splitChild? row12134Orientation.signs box12134_3_gram133_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram133_right := by decide +kernel

private def box12134_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram133_left.bind (run row12134Orientation.signs 14 0xa073a04370434031431043988471403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_3_gram134_run0 : Option (Grid 12) := box12134_3_gram134_run0Rows.map Grid.ofRows
private theorem box12134_3_gram134_run0_eq : (box12134_3_gram133_left.bind (run row12134Orientation.signs 14 0xa073a04370434031431043988471403143988173847143a787a3a893)) = box12134_3_gram134_run0 := by decide +kernel

private theorem box12134_3_gram134_run : box12134_3_gram133_left.bind (run row12134Orientation.signs 14 0xa073a04370434031431043988471403143988173847143a787a3a893) = box12134_3_gram134_run0 :=
  box12134_3_gram134_run0_eq

def box12134_3_gram134 : Tree 12 := .close 14 0xa073a04370434031431043988471403143988173847143a787a3a893
private theorem box12134_3_gram134_checked : box12134_3_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram133_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram134_run (by decide +kernel)

private def box12134_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram133_right.bind (run row12134Orientation.signs 4 0x9783a07387a3a893))).map Grid.toRows)
private def box12134_3_gram135_run0 : Option (Grid 12) := box12134_3_gram135_run0Rows.map Grid.ofRows
private theorem box12134_3_gram135_run0_eq : (box12134_3_gram133_right.bind (run row12134Orientation.signs 4 0x9783a07387a3a893)) = box12134_3_gram135_run0 := by decide +kernel

private theorem box12134_3_gram135_run : box12134_3_gram133_right.bind (run row12134Orientation.signs 4 0x9783a07387a3a893) = box12134_3_gram135_run0 :=
  box12134_3_gram135_run0_eq

private def box12134_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram135_run0 0 0 9 10 (87492275760242) false).map Grid.toRows)
private def box12134_3_gram135_left : Option (Grid 12) := box12134_3_gram135_leftRows.map Grid.ofRows
private theorem box12134_3_gram135_left_eq : splitChild? row12134Orientation.signs box12134_3_gram135_run0 0 0 9 10 (87492275760242) false = box12134_3_gram135_left := by decide +kernel

private def box12134_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram135_run0 0 0 9 10 (87492275760242) true).map Grid.toRows)
private def box12134_3_gram135_right : Option (Grid 12) := box12134_3_gram135_rightRows.map Grid.ofRows
private theorem box12134_3_gram135_right_eq : splitChild? row12134Orientation.signs box12134_3_gram135_run0 0 0 9 10 (87492275760242) true = box12134_3_gram135_right := by decide +kernel

private def box12134_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram135_left.bind (run row12134Orientation.signs 14 0x431040a990a3a093a0734391709190419731403143a9917497a390a3))).map Grid.toRows)
private def box12134_3_gram136_run0 : Option (Grid 12) := box12134_3_gram136_run0Rows.map Grid.ofRows
private theorem box12134_3_gram136_run0_eq : (box12134_3_gram135_left.bind (run row12134Orientation.signs 14 0x431040a990a3a093a0734391709190419731403143a9917497a390a3)) = box12134_3_gram136_run0 := by decide +kernel

private theorem box12134_3_gram136_run : box12134_3_gram135_left.bind (run row12134Orientation.signs 14 0x431040a990a3a093a0734391709190419731403143a9917497a390a3) = box12134_3_gram136_run0 :=
  box12134_3_gram136_run0_eq

def box12134_3_gram136 : Tree 12 := .close 14 0x431040a990a3a093a0734391709190419731403143a9917497a390a3
private theorem box12134_3_gram136_checked : box12134_3_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram135_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram136_run (by decide +kernel)

private def box12134_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram135_right.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_3_gram137_run0 : Option (Grid 12) := box12134_3_gram137_run0Rows.map Grid.ofRows
private theorem box12134_3_gram137_run0_eq : (box12134_3_gram135_right.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497a39783b4a943a987a3a893)) = box12134_3_gram137_run0 := by decide +kernel

private theorem box12134_3_gram137_run : box12134_3_gram135_right.bind (run row12134Orientation.signs 10 0x304143b9b3a7b79497a39783b4a943a987a3a893) = box12134_3_gram137_run0 :=
  box12134_3_gram137_run0_eq

def box12134_3_gram137 : Tree 12 := .close 10 0x304143b9b3a7b79497a39783b4a943a987a3a893
private theorem box12134_3_gram137_checked : box12134_3_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram137_run (by decide +kernel)

def box12134_3_gram135 : Tree 12 := .split 4 0x9783a07387a3a893 9 10 (87492275760242) box12134_3_gram136 box12134_3_gram137
private theorem box12134_3_gram135_checked : box12134_3_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram135_run box12134_3_gram135_left_eq box12134_3_gram135_right_eq box12134_3_gram136_checked box12134_3_gram137_checked

def box12134_3_gram133 : Tree 12 := .split 1 0x8193 3 10 (-87492275760244) box12134_3_gram134 box12134_3_gram135
private theorem box12134_3_gram133_checked : box12134_3_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram129_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram133_run box12134_3_gram133_left_eq box12134_3_gram133_right_eq box12134_3_gram134_checked box12134_3_gram135_checked

def box12134_3_gram129 : Tree 12 := .split 1 0xb4a9 3 9 (134601616162643) box12134_3_gram130 box12134_3_gram133
private theorem box12134_3_gram129_checked : box12134_3_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram129_run box12134_3_gram129_left_eq box12134_3_gram129_right_eq box12134_3_gram130_checked box12134_3_gram133_checked

def box12134_3_gram127 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram128 box12134_3_gram129
private theorem box12134_3_gram127_checked : box12134_3_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram127_run box12134_3_gram127_left_eq box12134_3_gram127_right_eq box12134_3_gram128_checked box12134_3_gram129_checked

private theorem box12134_3_gram138_run : box12134_3_gram126_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram126_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram126_right

private def box12134_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram126_right 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram138_left : Option (Grid 12) := box12134_3_gram138_leftRows.map Grid.ofRows
private theorem box12134_3_gram138_left_eq : splitChild? row12134Orientation.signs box12134_3_gram126_right 0 0 9 10 (63937605559042) false = box12134_3_gram138_left := by decide +kernel

private def box12134_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram126_right 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram138_right : Option (Grid 12) := box12134_3_gram138_rightRows.map Grid.ofRows
private theorem box12134_3_gram138_right_eq : splitChild? row12134Orientation.signs box12134_3_gram126_right 0 0 9 10 (63937605559042) true = box12134_3_gram138_right := by decide +kernel

private def box12134_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram138_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b394a3944310a9b4b7944031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_3_gram139_run0 : Option (Grid 12) := box12134_3_gram139_run0Rows.map Grid.ofRows
private theorem box12134_3_gram139_run0_eq : (box12134_3_gram138_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b394a3944310a9b4b7944031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893)) = box12134_3_gram139_run0 := by decide +kernel

private theorem box12134_3_gram139_run : box12134_3_gram138_left.bind (run row12134Orientation.signs 21 0x304143bab3a7b394a3944310a9b4b7944031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893) = box12134_3_gram139_run0 :=
  box12134_3_gram139_run0_eq

def box12134_3_gram139 : Tree 12 := .close 21 0x304143bab3a7b394a3944310a9b4b7944031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_3_gram139_checked : box12134_3_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram139_run (by decide +kernel)

private def box12134_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram138_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_3_gram140_run0 : Option (Grid 12) := box12134_3_gram140_run0Rows.map Grid.ofRows
private theorem box12134_3_gram140_run0_eq : (box12134_3_gram138_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_3_gram140_run0 := by decide +kernel

private theorem box12134_3_gram140_run : box12134_3_gram138_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_3_gram140_run0 :=
  box12134_3_gram140_run0_eq

private def box12134_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram140_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram140_left : Option (Grid 12) := box12134_3_gram140_leftRows.map Grid.ofRows
private theorem box12134_3_gram140_left_eq : splitChild? row12134Orientation.signs box12134_3_gram140_run0 0 0 3 9 (134601616162643) false = box12134_3_gram140_left := by decide +kernel

private def box12134_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram140_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram140_right : Option (Grid 12) := box12134_3_gram140_rightRows.map Grid.ofRows
private theorem box12134_3_gram140_right_eq : splitChild? row12134Orientation.signs box12134_3_gram140_run0 0 0 3 9 (134601616162643) true = box12134_3_gram140_right := by decide +kernel

private def box12134_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram140_left.bind (run row12134Orientation.signs 21 0x304143b9b3a793a4b794a39497834310403143108731403143a981934391917497bab794978387a3a893))).map Grid.toRows)
private def box12134_3_gram141_run0 : Option (Grid 12) := box12134_3_gram141_run0Rows.map Grid.ofRows
private theorem box12134_3_gram141_run0_eq : (box12134_3_gram140_left.bind (run row12134Orientation.signs 21 0x304143b9b3a793a4b794a39497834310403143108731403143a981934391917497bab794978387a3a893)) = box12134_3_gram141_run0 := by decide +kernel

private theorem box12134_3_gram141_run : box12134_3_gram140_left.bind (run row12134Orientation.signs 21 0x304143b9b3a793a4b794a39497834310403143108731403143a981934391917497bab794978387a3a893) = box12134_3_gram141_run0 :=
  box12134_3_gram141_run0_eq

def box12134_3_gram141 : Tree 12 := .close 21 0x304143b9b3a793a4b794a39497834310403143108731403143a981934391917497bab794978387a3a893
private theorem box12134_3_gram141_checked : box12134_3_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram140_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram141_run (by decide +kernel)

private def box12134_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram140_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_3_gram142_run0 : Option (Grid 12) := box12134_3_gram142_run0Rows.map Grid.ofRows
private theorem box12134_3_gram142_run0_eq : (box12134_3_gram140_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_3_gram142_run0 := by decide +kernel

private theorem box12134_3_gram142_run : box12134_3_gram140_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_3_gram142_run0 :=
  box12134_3_gram142_run0_eq

private def box12134_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram142_run0 0 0 3 10 (-40382935357843) false).map Grid.toRows)
private def box12134_3_gram142_left : Option (Grid 12) := box12134_3_gram142_leftRows.map Grid.ofRows
private theorem box12134_3_gram142_left_eq : splitChild? row12134Orientation.signs box12134_3_gram142_run0 0 0 3 10 (-40382935357843) false = box12134_3_gram142_left := by decide +kernel

private def box12134_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram142_run0 0 0 3 10 (-40382935357843) true).map Grid.toRows)
private def box12134_3_gram142_right : Option (Grid 12) := box12134_3_gram142_rightRows.map Grid.ofRows
private theorem box12134_3_gram142_right_eq : splitChild? row12134Orientation.signs box12134_3_gram142_run0 0 0 3 10 (-40382935357843) true = box12134_3_gram142_right := by decide +kernel

private def box12134_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram142_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394431040314391917497bab794978387a3a893))).map Grid.toRows)
private def box12134_3_gram143_run0 : Option (Grid 12) := box12134_3_gram143_run0Rows.map Grid.ofRows
private theorem box12134_3_gram143_run0_eq : (box12134_3_gram142_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394431040314391917497bab794978387a3a893)) = box12134_3_gram143_run0 := by decide +kernel

private theorem box12134_3_gram143_run : box12134_3_gram142_left.bind (run row12134Orientation.signs 14 0x304143bab3a9b3a7b394431040314391917497bab794978387a3a893) = box12134_3_gram143_run0 :=
  box12134_3_gram143_run0_eq

def box12134_3_gram143 : Tree 12 := .close 14 0x304143bab3a9b3a7b394431040314391917497bab794978387a3a893
private theorem box12134_3_gram143_checked : box12134_3_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram143_run (by decide +kernel)

private def box12134_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram142_right.bind (run row12134Orientation.signs 16 0xa094a093a073907370439041403143104031431043a94391403143a7917497a3))).map Grid.toRows)
private def box12134_3_gram144_run0 : Option (Grid 12) := box12134_3_gram144_run0Rows.map Grid.ofRows
private theorem box12134_3_gram144_run0_eq : (box12134_3_gram142_right.bind (run row12134Orientation.signs 16 0xa094a093a073907370439041403143104031431043a94391403143a7917497a3)) = box12134_3_gram144_run0 := by decide +kernel

private theorem box12134_3_gram144_run : box12134_3_gram142_right.bind (run row12134Orientation.signs 16 0xa094a093a073907370439041403143104031431043a94391403143a7917497a3) = box12134_3_gram144_run0 :=
  box12134_3_gram144_run0_eq

def box12134_3_gram144 : Tree 12 := .close 16 0xa094a093a073907370439041403143104031431043a94391403143a7917497a3
private theorem box12134_3_gram144_checked : box12134_3_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram144_run (by decide +kernel)

def box12134_3_gram142 : Tree 12 := .split 3 0x978387a3a893 3 10 (-40382935357843) box12134_3_gram143 box12134_3_gram144
private theorem box12134_3_gram142_checked : box12134_3_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram142_run box12134_3_gram142_left_eq box12134_3_gram142_right_eq box12134_3_gram143_checked box12134_3_gram144_checked

def box12134_3_gram140 : Tree 12 := .split 1 0xb4a9 3 9 (134601616162643) box12134_3_gram141 box12134_3_gram142
private theorem box12134_3_gram140_checked : box12134_3_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram140_run box12134_3_gram140_left_eq box12134_3_gram140_right_eq box12134_3_gram141_checked box12134_3_gram142_checked

def box12134_3_gram138 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram139 box12134_3_gram140
private theorem box12134_3_gram138_checked : box12134_3_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram126_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram138_run box12134_3_gram138_left_eq box12134_3_gram138_right_eq box12134_3_gram139_checked box12134_3_gram140_checked

def box12134_3_gram126 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box12134_3_gram127 box12134_3_gram138
private theorem box12134_3_gram126_checked : box12134_3_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram126_run box12134_3_gram126_left_eq box12134_3_gram126_right_eq box12134_3_gram127_checked box12134_3_gram138_checked

private def box12134_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram125_right.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_3_gram145_run0 : Option (Grid 12) := box12134_3_gram145_run0Rows.map Grid.ofRows
private theorem box12134_3_gram145_run0_eq : (box12134_3_gram125_right.bind (run row12134Orientation.signs 1 0x9183)) = box12134_3_gram145_run0 := by decide +kernel

private theorem box12134_3_gram145_run : box12134_3_gram125_right.bind (run row12134Orientation.signs 1 0x9183) = box12134_3_gram145_run0 :=
  box12134_3_gram145_run0_eq

private def box12134_3_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram145_left : Option (Grid 12) := box12134_3_gram145_leftRows.map Grid.ofRows
private theorem box12134_3_gram145_left_eq : splitChild? row12134Orientation.signs box12134_3_gram145_run0 0 0 3 10 (-63937605559043) false = box12134_3_gram145_left := by decide +kernel

private def box12134_3_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram145_right : Option (Grid 12) := box12134_3_gram145_rightRows.map Grid.ofRows
private theorem box12134_3_gram145_right_eq : splitChild? row12134Orientation.signs box12134_3_gram145_run0 0 0 3 10 (-63937605559043) true = box12134_3_gram145_right := by decide +kernel

private theorem box12134_3_gram146_run : box12134_3_gram145_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram145_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram145_left

private def box12134_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_left 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram146_left : Option (Grid 12) := box12134_3_gram146_leftRows.map Grid.ofRows
private theorem box12134_3_gram146_left_eq : splitChild? row12134Orientation.signs box12134_3_gram145_left 0 0 9 10 (63937605559042) false = box12134_3_gram146_left := by decide +kernel

private def box12134_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_left 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram146_right : Option (Grid 12) := box12134_3_gram146_rightRows.map Grid.ofRows
private theorem box12134_3_gram146_right_eq : splitChild? row12134Orientation.signs box12134_3_gram145_left 0 0 9 10 (63937605559042) true = box12134_3_gram146_right := by decide +kernel

private def box12134_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram146_left.bind (run row12134Orientation.signs 11 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_3_gram147_run0 : Option (Grid 12) := box12134_3_gram147_run0Rows.map Grid.ofRows
private theorem box12134_3_gram147_run0_eq : (box12134_3_gram146_left.bind (run row12134Orientation.signs 11 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_3_gram147_run0 := by decide +kernel

private theorem box12134_3_gram147_run : box12134_3_gram146_left.bind (run row12134Orientation.signs 11 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_3_gram147_run0 :=
  box12134_3_gram147_run0_eq

private def box12134_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram147_run0 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram147_left : Option (Grid 12) := box12134_3_gram147_leftRows.map Grid.ofRows
private theorem box12134_3_gram147_left_eq : splitChild? row12134Orientation.signs box12134_3_gram147_run0 0 0 3 9 (181710956565044) false = box12134_3_gram147_left := by decide +kernel

private def box12134_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram147_run0 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram147_right : Option (Grid 12) := box12134_3_gram147_rightRows.map Grid.ofRows
private theorem box12134_3_gram147_right_eq : splitChild? row12134Orientation.signs box12134_3_gram147_run0 0 0 3 9 (181710956565044) true = box12134_3_gram147_right := by decide +kernel

private def box12134_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram147_left.bind (run row12134Orientation.signs 16 0xa19791a4a19497a391a3a391a197a194917497a3978387919174978387318193))).map Grid.toRows)
private def box12134_3_gram148_run0 : Option (Grid 12) := box12134_3_gram148_run0Rows.map Grid.ofRows
private theorem box12134_3_gram148_run0_eq : (box12134_3_gram147_left.bind (run row12134Orientation.signs 16 0xa19791a4a19497a391a3a391a197a194917497a3978387919174978387318193)) = box12134_3_gram148_run0 := by decide +kernel

private theorem box12134_3_gram148_run : box12134_3_gram147_left.bind (run row12134Orientation.signs 16 0xa19791a4a19497a391a3a391a197a194917497a3978387919174978387318193) = box12134_3_gram148_run0 :=
  box12134_3_gram148_run0_eq

def box12134_3_gram148 : Tree 12 := .close 16 0xa19791a4a19497a391a3a391a197a194917497a3978387919174978387318193
private theorem box12134_3_gram148_checked : box12134_3_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram148_run (by decide +kernel)

private def box12134_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram147_right.bind (run row12134Orientation.signs 17 0x9741973171baa1b9b1a991a7a197b794b1949174978397a197418731a19481939183))).map Grid.toRows)
private def box12134_3_gram149_run0 : Option (Grid 12) := box12134_3_gram149_run0Rows.map Grid.ofRows
private theorem box12134_3_gram149_run0_eq : (box12134_3_gram147_right.bind (run row12134Orientation.signs 17 0x9741973171baa1b9b1a991a7a197b794b1949174978397a197418731a19481939183)) = box12134_3_gram149_run0 := by decide +kernel

private theorem box12134_3_gram149_run : box12134_3_gram147_right.bind (run row12134Orientation.signs 17 0x9741973171baa1b9b1a991a7a197b794b1949174978397a197418731a19481939183) = box12134_3_gram149_run0 :=
  box12134_3_gram149_run0_eq

def box12134_3_gram149 : Tree 12 := .close 17 0x9741973171baa1b9b1a991a7a197b794b1949174978397a197418731a19481939183
private theorem box12134_3_gram149_checked : box12134_3_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram149_run (by decide +kernel)

def box12134_3_gram147 : Tree 12 := .split 11 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (181710956565044) box12134_3_gram148 box12134_3_gram149
private theorem box12134_3_gram147_checked : box12134_3_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram147_run box12134_3_gram147_left_eq box12134_3_gram147_right_eq box12134_3_gram148_checked box12134_3_gram149_checked

private theorem box12134_3_gram150_run : box12134_3_gram146_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram146_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram146_right

private def box12134_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram146_right 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram150_left : Option (Grid 12) := box12134_3_gram150_leftRows.map Grid.ofRows
private theorem box12134_3_gram150_left_eq : splitChild? row12134Orientation.signs box12134_3_gram146_right 0 0 3 9 (181710956565044) false = box12134_3_gram150_left := by decide +kernel

private def box12134_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram146_right 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram150_right : Option (Grid 12) := box12134_3_gram150_rightRows.map Grid.ofRows
private theorem box12134_3_gram150_right_eq : splitChild? row12134Orientation.signs box12134_3_gram146_right 0 0 3 9 (181710956565044) true = box12134_3_gram150_right := by decide +kernel

private def box12134_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram150_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_3_gram151_run0 : Option (Grid 12) := box12134_3_gram151_run0Rows.map Grid.ofRows
private theorem box12134_3_gram151_run0_eq : (box12134_3_gram150_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_3_gram151_run0 := by decide +kernel

private theorem box12134_3_gram151_run : box12134_3_gram150_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_3_gram151_run0 :=
  box12134_3_gram151_run0_eq

private def box12134_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram151_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram151_left : Option (Grid 12) := box12134_3_gram151_leftRows.map Grid.ofRows
private theorem box12134_3_gram151_left_eq : splitChild? row12134Orientation.signs box12134_3_gram151_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram151_left := by decide +kernel

private def box12134_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram151_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram151_right : Option (Grid 12) := box12134_3_gram151_rightRows.map Grid.ofRows
private theorem box12134_3_gram151_right_eq : splitChild? row12134Orientation.signs box12134_3_gram151_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram151_right := by decide +kernel

private def box12134_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram151_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_3_gram152_run0 : Option (Grid 12) := box12134_3_gram152_run0Rows.map Grid.ofRows
private theorem box12134_3_gram152_run0_eq : (box12134_3_gram151_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_3_gram152_run0 := by decide +kernel

private theorem box12134_3_gram152_run : box12134_3_gram151_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_3_gram152_run0 :=
  box12134_3_gram152_run0_eq

def box12134_3_gram152 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_3_gram152_checked : box12134_3_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram152_run (by decide +kernel)

private theorem box12134_3_gram153_run : box12134_3_gram151_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram151_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram151_right

private def box12134_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram151_right 0 0 9 10 (87492275760242) false).map Grid.toRows)
private def box12134_3_gram153_left : Option (Grid 12) := box12134_3_gram153_leftRows.map Grid.ofRows
private theorem box12134_3_gram153_left_eq : splitChild? row12134Orientation.signs box12134_3_gram151_right 0 0 9 10 (87492275760242) false = box12134_3_gram153_left := by decide +kernel

private def box12134_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram151_right 0 0 9 10 (87492275760242) true).map Grid.toRows)
private def box12134_3_gram153_right : Option (Grid 12) := box12134_3_gram153_rightRows.map Grid.ofRows
private theorem box12134_3_gram153_right_eq : splitChild? row12134Orientation.signs box12134_3_gram151_right 0 0 9 10 (87492275760242) true = box12134_3_gram153_right := by decide +kernel

private def box12134_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram153_left.bind (run row12134Orientation.signs 18 0xa093a073709190419031403143a9917497a397838791439191749783974197a487a3a893))).map Grid.toRows)
private def box12134_3_gram154_run0 : Option (Grid 12) := box12134_3_gram154_run0Rows.map Grid.ofRows
private theorem box12134_3_gram154_run0_eq : (box12134_3_gram153_left.bind (run row12134Orientation.signs 18 0xa093a073709190419031403143a9917497a397838791439191749783974197a487a3a893)) = box12134_3_gram154_run0 := by decide +kernel

private theorem box12134_3_gram154_run : box12134_3_gram153_left.bind (run row12134Orientation.signs 18 0xa093a073709190419031403143a9917497a397838791439191749783974197a487a3a893) = box12134_3_gram154_run0 :=
  box12134_3_gram154_run0_eq

def box12134_3_gram154 : Tree 12 := .close 18 0xa093a073709190419031403143a9917497a397838791439191749783974197a487a3a893
private theorem box12134_3_gram154_checked : box12134_3_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram153_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram154_run (by decide +kernel)

private def box12134_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram153_right.bind (run row12134Orientation.signs 11 0xa094a0434031439890a3a0737081847143a987a3a893))).map Grid.toRows)
private def box12134_3_gram155_run0 : Option (Grid 12) := box12134_3_gram155_run0Rows.map Grid.ofRows
private theorem box12134_3_gram155_run0_eq : (box12134_3_gram153_right.bind (run row12134Orientation.signs 11 0xa094a0434031439890a3a0737081847143a987a3a893)) = box12134_3_gram155_run0 := by decide +kernel

private theorem box12134_3_gram155_run : box12134_3_gram153_right.bind (run row12134Orientation.signs 11 0xa094a0434031439890a3a0737081847143a987a3a893) = box12134_3_gram155_run0 :=
  box12134_3_gram155_run0_eq

def box12134_3_gram155 : Tree 12 := .close 11 0xa094a0434031439890a3a0737081847143a987a3a893
private theorem box12134_3_gram155_checked : box12134_3_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram153_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram155_run (by decide +kernel)

def box12134_3_gram153 : Tree 12 := .split 0 0x0 9 10 (87492275760242) box12134_3_gram154 box12134_3_gram155
private theorem box12134_3_gram153_checked : box12134_3_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram153_run box12134_3_gram153_left_eq box12134_3_gram153_right_eq box12134_3_gram154_checked box12134_3_gram155_checked

def box12134_3_gram151 : Tree 12 := .split 2 0x81939031 3 10 (-87492275760244) box12134_3_gram152 box12134_3_gram153
private theorem box12134_3_gram151_checked : box12134_3_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram151_run box12134_3_gram151_left_eq box12134_3_gram151_right_eq box12134_3_gram152_checked box12134_3_gram153_checked

private def box12134_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram150_right.bind (run row12134Orientation.signs 21 0xa093a07390a1a0917091a197a1949174a09397838791903191749783a073708197418731819397839183))).map Grid.toRows)
private def box12134_3_gram156_run0 : Option (Grid 12) := box12134_3_gram156_run0Rows.map Grid.ofRows
private theorem box12134_3_gram156_run0_eq : (box12134_3_gram150_right.bind (run row12134Orientation.signs 21 0xa093a07390a1a0917091a197a1949174a09397838791903191749783a073708197418731819397839183)) = box12134_3_gram156_run0 := by decide +kernel

private theorem box12134_3_gram156_run : box12134_3_gram150_right.bind (run row12134Orientation.signs 21 0xa093a07390a1a0917091a197a1949174a09397838791903191749783a073708197418731819397839183) = box12134_3_gram156_run0 :=
  box12134_3_gram156_run0_eq

def box12134_3_gram156 : Tree 12 := .close 21 0xa093a07390a1a0917091a197a1949174a09397838791903191749783a073708197418731819397839183
private theorem box12134_3_gram156_checked : box12134_3_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram150_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram156_run (by decide +kernel)

def box12134_3_gram150 : Tree 12 := .split 0 0x0 3 9 (181710956565044) box12134_3_gram151 box12134_3_gram156
private theorem box12134_3_gram150_checked : box12134_3_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram146_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram150_run box12134_3_gram150_left_eq box12134_3_gram150_right_eq box12134_3_gram151_checked box12134_3_gram156_checked

def box12134_3_gram146 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram147 box12134_3_gram150
private theorem box12134_3_gram146_checked : box12134_3_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram146_run box12134_3_gram146_left_eq box12134_3_gram146_right_eq box12134_3_gram147_checked box12134_3_gram150_checked

private theorem box12134_3_gram157_run : box12134_3_gram145_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram145_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram145_right

private def box12134_3_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_right 0 0 9 10 (63937605559042) false).map Grid.toRows)
private def box12134_3_gram157_left : Option (Grid 12) := box12134_3_gram157_leftRows.map Grid.ofRows
private theorem box12134_3_gram157_left_eq : splitChild? row12134Orientation.signs box12134_3_gram145_right 0 0 9 10 (63937605559042) false = box12134_3_gram157_left := by decide +kernel

private def box12134_3_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram145_right 0 0 9 10 (63937605559042) true).map Grid.toRows)
private def box12134_3_gram157_right : Option (Grid 12) := box12134_3_gram157_rightRows.map Grid.ofRows
private theorem box12134_3_gram157_right_eq : splitChild? row12134Orientation.signs box12134_3_gram145_right 0 0 9 10 (63937605559042) true = box12134_3_gram157_right := by decide +kernel

private def box12134_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram157_left.bind (run row12134Orientation.signs 31 0x304143a943bab3a9a9b4b39443914310b4a9a9b491749783879140314310b4a991749783879143914031917497838791819343919174978397a487a3a893))).map Grid.toRows)
private def box12134_3_gram158_run0 : Option (Grid 12) := box12134_3_gram158_run0Rows.map Grid.ofRows
private theorem box12134_3_gram158_run0_eq : (box12134_3_gram157_left.bind (run row12134Orientation.signs 31 0x304143a943bab3a9a9b4b39443914310b4a9a9b491749783879140314310b4a991749783879143914031917497838791819343919174978397a487a3a893)) = box12134_3_gram158_run0 := by decide +kernel

private theorem box12134_3_gram158_run : box12134_3_gram157_left.bind (run row12134Orientation.signs 31 0x304143a943bab3a9a9b4b39443914310b4a9a9b491749783879140314310b4a991749783879143914031917497838791819343919174978397a487a3a893) = box12134_3_gram158_run0 :=
  box12134_3_gram158_run0_eq

def box12134_3_gram158 : Tree 12 := .close 31 0x304143a943bab3a9a9b4b39443914310b4a9a9b491749783879140314310b4a991749783879143914031917497838791819343919174978397a487a3a893
private theorem box12134_3_gram158_checked : box12134_3_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram157_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram158_run (by decide +kernel)

private theorem box12134_3_gram159_run : box12134_3_gram157_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram157_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram157_right

private def box12134_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram157_right 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram159_left : Option (Grid 12) := box12134_3_gram159_leftRows.map Grid.ofRows
private theorem box12134_3_gram159_left_eq : splitChild? row12134Orientation.signs box12134_3_gram157_right 0 0 3 9 (181710956565044) false = box12134_3_gram159_left := by decide +kernel

private def box12134_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram157_right 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram159_right : Option (Grid 12) := box12134_3_gram159_rightRows.map Grid.ofRows
private theorem box12134_3_gram159_right_eq : splitChild? row12134Orientation.signs box12134_3_gram157_right 0 0 3 9 (181710956565044) true = box12134_3_gram159_right := by decide +kernel

private def box12134_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram159_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183))).map Grid.toRows)
private def box12134_3_gram160_run0 : Option (Grid 12) := box12134_3_gram160_run0Rows.map Grid.ofRows
private theorem box12134_3_gram160_run0_eq : (box12134_3_gram159_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183)) = box12134_3_gram160_run0 := by decide +kernel

private theorem box12134_3_gram160_run : box12134_3_gram159_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183) = box12134_3_gram160_run0 :=
  box12134_3_gram160_run0_eq

private def box12134_3_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram160_run0 0 0 3 10 (-40382935357843) false).map Grid.toRows)
private def box12134_3_gram160_left : Option (Grid 12) := box12134_3_gram160_leftRows.map Grid.ofRows
private theorem box12134_3_gram160_left_eq : splitChild? row12134Orientation.signs box12134_3_gram160_run0 0 0 3 10 (-40382935357843) false = box12134_3_gram160_left := by decide +kernel

private def box12134_3_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram160_run0 0 0 3 10 (-40382935357843) true).map Grid.toRows)
private def box12134_3_gram160_right : Option (Grid 12) := box12134_3_gram160_rightRows.map Grid.ofRows
private theorem box12134_3_gram160_right_eq : splitChild? row12134Orientation.signs box12134_3_gram160_run0 0 0 3 10 (-40382935357843) true = box12134_3_gram160_right := by decide +kernel

private def box12134_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram160_left.bind (run row12134Orientation.signs 23 0x30a7a09490a370a3a0937093904140314310a0734391708140319174819397838791439191749783974197a387a3))).map Grid.toRows)
private def box12134_3_gram161_run0 : Option (Grid 12) := box12134_3_gram161_run0Rows.map Grid.ofRows
private theorem box12134_3_gram161_run0_eq : (box12134_3_gram160_left.bind (run row12134Orientation.signs 23 0x30a7a09490a370a3a0937093904140314310a0734391708140319174819397838791439191749783974197a387a3)) = box12134_3_gram161_run0 := by decide +kernel

private theorem box12134_3_gram161_run : box12134_3_gram160_left.bind (run row12134Orientation.signs 23 0x30a7a09490a370a3a0937093904140314310a0734391708140319174819397838791439191749783974197a387a3) = box12134_3_gram161_run0 :=
  box12134_3_gram161_run0_eq

def box12134_3_gram161 : Tree 12 := .close 23 0x30a7a09490a370a3a0937093904140314310a0734391708140319174819397838791439191749783974197a387a3
private theorem box12134_3_gram161_checked : box12134_3_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram160_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram161_run (by decide +kernel)

private def box12134_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram160_right.bind (run row12134Orientation.signs 16 0x907370439041403143104031431043a9917497834391403143a7917497a387a3))).map Grid.toRows)
private def box12134_3_gram162_run0 : Option (Grid 12) := box12134_3_gram162_run0Rows.map Grid.ofRows
private theorem box12134_3_gram162_run0_eq : (box12134_3_gram160_right.bind (run row12134Orientation.signs 16 0x907370439041403143104031431043a9917497834391403143a7917497a387a3)) = box12134_3_gram162_run0 := by decide +kernel

private theorem box12134_3_gram162_run : box12134_3_gram160_right.bind (run row12134Orientation.signs 16 0x907370439041403143104031431043a9917497834391403143a7917497a387a3) = box12134_3_gram162_run0 :=
  box12134_3_gram162_run0_eq

def box12134_3_gram162 : Tree 12 := .close 16 0x907370439041403143104031431043a9917497834391403143a7917497a387a3
private theorem box12134_3_gram162_checked : box12134_3_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram160_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram162_run (by decide +kernel)

def box12134_3_gram160 : Tree 12 := .split 5 0x978387a3a89381939183 3 10 (-40382935357843) box12134_3_gram161 box12134_3_gram162
private theorem box12134_3_gram160_checked : box12134_3_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram159_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram160_run box12134_3_gram160_left_eq box12134_3_gram160_right_eq box12134_3_gram161_checked box12134_3_gram162_checked

private def box12134_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram159_right.bind (run row12134Orientation.signs 12 0x304143919174978387919174978397418731819397839183))).map Grid.toRows)
private def box12134_3_gram163_run0 : Option (Grid 12) := box12134_3_gram163_run0Rows.map Grid.ofRows
private theorem box12134_3_gram163_run0_eq : (box12134_3_gram159_right.bind (run row12134Orientation.signs 12 0x304143919174978387919174978397418731819397839183)) = box12134_3_gram163_run0 := by decide +kernel

private theorem box12134_3_gram163_run : box12134_3_gram159_right.bind (run row12134Orientation.signs 12 0x304143919174978387919174978397418731819397839183) = box12134_3_gram163_run0 :=
  box12134_3_gram163_run0_eq

def box12134_3_gram163 : Tree 12 := .close 12 0x304143919174978387919174978397418731819397839183
private theorem box12134_3_gram163_checked : box12134_3_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram159_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram163_run (by decide +kernel)

def box12134_3_gram159 : Tree 12 := .split 0 0x0 3 9 (181710956565044) box12134_3_gram160 box12134_3_gram163
private theorem box12134_3_gram159_checked : box12134_3_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram157_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram159_run box12134_3_gram159_left_eq box12134_3_gram159_right_eq box12134_3_gram160_checked box12134_3_gram163_checked

def box12134_3_gram157 : Tree 12 := .split 0 0x0 9 10 (63937605559042) box12134_3_gram158 box12134_3_gram159
private theorem box12134_3_gram157_checked : box12134_3_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram157_run box12134_3_gram157_left_eq box12134_3_gram157_right_eq box12134_3_gram158_checked box12134_3_gram159_checked

def box12134_3_gram145 : Tree 12 := .split 1 0x9183 3 10 (-63937605559043) box12134_3_gram146 box12134_3_gram157
private theorem box12134_3_gram145_checked : box12134_3_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram145_run box12134_3_gram145_left_eq box12134_3_gram145_right_eq box12134_3_gram146_checked box12134_3_gram157_checked

def box12134_3_gram125 : Tree 12 := .split 1 0x97a4 3 9 (158156286363844) box12134_3_gram126 box12134_3_gram145
private theorem box12134_3_gram125_checked : box12134_3_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram125_run box12134_3_gram125_left_eq box12134_3_gram125_right_eq box12134_3_gram126_checked box12134_3_gram145_checked

private def box12134_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram124_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_3_gram164_run0 : Option (Grid 12) := box12134_3_gram164_run0Rows.map Grid.ofRows
private theorem box12134_3_gram164_run0_eq : (box12134_3_gram124_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_3_gram164_run0 := by decide +kernel

private theorem box12134_3_gram164_run : box12134_3_gram124_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_3_gram164_run0 :=
  box12134_3_gram164_run0_eq

private def box12134_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram164_run0 0 0 3 9 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram164_left : Option (Grid 12) := box12134_3_gram164_leftRows.map Grid.ofRows
private theorem box12134_3_gram164_left_eq : splitChild? row12134Orientation.signs box12134_3_gram164_run0 0 0 3 9 (158156286363844) false = box12134_3_gram164_left := by decide +kernel

private def box12134_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram164_run0 0 0 3 9 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram164_right : Option (Grid 12) := box12134_3_gram164_rightRows.map Grid.ofRows
private theorem box12134_3_gram164_right_eq : splitChild? row12134Orientation.signs box12134_3_gram164_run0 0 0 3 9 (158156286363844) true = box12134_3_gram164_right := by decide +kernel

private theorem box12134_3_gram165_run : box12134_3_gram164_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram164_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram164_left

private def box12134_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram164_left 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram165_left : Option (Grid 12) := box12134_3_gram165_leftRows.map Grid.ofRows
private theorem box12134_3_gram165_left_eq : splitChild? row12134Orientation.signs box12134_3_gram164_left 0 0 3 10 (-63937605559043) false = box12134_3_gram165_left := by decide +kernel

private def box12134_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram164_left 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram165_right : Option (Grid 12) := box12134_3_gram165_rightRows.map Grid.ofRows
private theorem box12134_3_gram165_right_eq : splitChild? row12134Orientation.signs box12134_3_gram164_left 0 0 3 10 (-63937605559043) true = box12134_3_gram165_right := by decide +kernel

private theorem box12134_3_gram166_run : box12134_3_gram165_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram165_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram165_left

private def box12134_3_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram165_left 0 0 9 10 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram166_left : Option (Grid 12) := box12134_3_gram166_leftRows.map Grid.ofRows
private theorem box12134_3_gram166_left_eq : splitChild? row12134Orientation.signs box12134_3_gram165_left 0 0 9 10 (158156286363844) false = box12134_3_gram166_left := by decide +kernel

private def box12134_3_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram165_left 0 0 9 10 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram166_right : Option (Grid 12) := box12134_3_gram166_rightRows.map Grid.ofRows
private theorem box12134_3_gram166_right_eq : splitChild? row12134Orientation.signs box12134_3_gram165_left 0 0 9 10 (158156286363844) true = box12134_3_gram166_right := by decide +kernel

private theorem box12134_3_gram167_run : box12134_3_gram166_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram166_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram166_left

private def box12134_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram166_left 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram167_left : Option (Grid 12) := box12134_3_gram167_leftRows.map Grid.ofRows
private theorem box12134_3_gram167_left_eq : splitChild? row12134Orientation.signs box12134_3_gram166_left 0 0 3 9 (134601616162643) false = box12134_3_gram167_left := by decide +kernel

private def box12134_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram166_left 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram167_right : Option (Grid 12) := box12134_3_gram167_rightRows.map Grid.ofRows
private theorem box12134_3_gram167_right_eq : splitChild? row12134Orientation.signs box12134_3_gram166_left 0 0 3 9 (134601616162643) true = box12134_3_gram167_right := by decide +kernel

private def box12134_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram167_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_3_gram168_run0 : Option (Grid 12) := box12134_3_gram168_run0Rows.map Grid.ofRows
private theorem box12134_3_gram168_run0_eq : (box12134_3_gram167_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_3_gram168_run0 := by decide +kernel

private theorem box12134_3_gram168_run : box12134_3_gram167_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_3_gram168_run0 :=
  box12134_3_gram168_run0_eq

private def box12134_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram168_run0 0 0 3 10 (-87492275760244) false).map Grid.toRows)
private def box12134_3_gram168_left : Option (Grid 12) := box12134_3_gram168_leftRows.map Grid.ofRows
private theorem box12134_3_gram168_left_eq : splitChild? row12134Orientation.signs box12134_3_gram168_run0 0 0 3 10 (-87492275760244) false = box12134_3_gram168_left := by decide +kernel

private def box12134_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram168_run0 0 0 3 10 (-87492275760244) true).map Grid.toRows)
private def box12134_3_gram168_right : Option (Grid 12) := box12134_3_gram168_rightRows.map Grid.ofRows
private theorem box12134_3_gram168_right_eq : splitChild? row12134Orientation.signs box12134_3_gram168_run0 0 0 3 10 (-87492275760244) true = box12134_3_gram168_right := by decide +kernel

private def box12134_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram168_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093))).map Grid.toRows)
private def box12134_3_gram169_run0 : Option (Grid 12) := box12134_3_gram169_run0Rows.map Grid.ofRows
private theorem box12134_3_gram169_run0_eq : (box12134_3_gram168_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093)) = box12134_3_gram169_run0 := by decide +kernel

private theorem box12134_3_gram169_run : box12134_3_gram168_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093) = box12134_3_gram169_run0 :=
  box12134_3_gram169_run0_eq

def box12134_3_gram169 : Tree 12 := .close 11 0xa83181a0a810a19491838173a073708187a3a893a093
private theorem box12134_3_gram169_checked : box12134_3_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram168_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram169_run (by decide +kernel)

private def box12134_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram168_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_3_gram170_run0 : Option (Grid 12) := box12134_3_gram170_run0Rows.map Grid.ofRows
private theorem box12134_3_gram170_run0_eq : (box12134_3_gram168_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893)) = box12134_3_gram170_run0 := by decide +kernel

private theorem box12134_3_gram170_run : box12134_3_gram168_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893) = box12134_3_gram170_run0 :=
  box12134_3_gram170_run0_eq

def box12134_3_gram170 : Tree 12 := .close 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893
private theorem box12134_3_gram170_checked : box12134_3_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram168_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram170_run (by decide +kernel)

def box12134_3_gram168 : Tree 12 := .split 2 0x81939031 3 10 (-87492275760244) box12134_3_gram169 box12134_3_gram170
private theorem box12134_3_gram168_checked : box12134_3_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram167_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram168_run box12134_3_gram168_left_eq box12134_3_gram168_right_eq box12134_3_gram169_checked box12134_3_gram170_checked

private def box12134_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram167_right.bind (run row12134Orientation.signs 16 0xa09490a3a093a0737081403143104031439884718731903187a3a89381939183))).map Grid.toRows)
private def box12134_3_gram171_run0 : Option (Grid 12) := box12134_3_gram171_run0Rows.map Grid.ofRows
private theorem box12134_3_gram171_run0_eq : (box12134_3_gram167_right.bind (run row12134Orientation.signs 16 0xa09490a3a093a0737081403143104031439884718731903187a3a89381939183)) = box12134_3_gram171_run0 := by decide +kernel

private theorem box12134_3_gram171_run : box12134_3_gram167_right.bind (run row12134Orientation.signs 16 0xa09490a3a093a0737081403143104031439884718731903187a3a89381939183) = box12134_3_gram171_run0 :=
  box12134_3_gram171_run0_eq

def box12134_3_gram171 : Tree 12 := .close 16 0xa09490a3a093a0737081403143104031439884718731903187a3a89381939183
private theorem box12134_3_gram171_checked : box12134_3_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram167_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram171_run (by decide +kernel)

def box12134_3_gram167 : Tree 12 := .split 0 0x0 3 9 (134601616162643) box12134_3_gram168 box12134_3_gram171
private theorem box12134_3_gram167_checked : box12134_3_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram166_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram167_run box12134_3_gram167_left_eq box12134_3_gram167_right_eq box12134_3_gram168_checked box12134_3_gram171_checked

private def box12134_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram166_right.bind (run row12134Orientation.signs 21 0x87a1a871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893))).map Grid.toRows)
private def box12134_3_gram172_run0 : Option (Grid 12) := box12134_3_gram172_run0Rows.map Grid.ofRows
private theorem box12134_3_gram172_run0_eq : (box12134_3_gram166_right.bind (run row12134Orientation.signs 21 0x87a1a871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893)) = box12134_3_gram172_run0 := by decide +kernel

private theorem box12134_3_gram172_run : box12134_3_gram166_right.bind (run row12134Orientation.signs 21 0x87a1a871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893) = box12134_3_gram172_run0 :=
  box12134_3_gram172_run0_eq

def box12134_3_gram172 : Tree 12 := .close 21 0x87a1a871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a491a4a19487a3a893
private theorem box12134_3_gram172_checked : box12134_3_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram172_run (by decide +kernel)

def box12134_3_gram166 : Tree 12 := .split 0 0x0 9 10 (158156286363844) box12134_3_gram167 box12134_3_gram172
private theorem box12134_3_gram166_checked : box12134_3_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram165_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram166_run box12134_3_gram166_left_eq box12134_3_gram166_right_eq box12134_3_gram167_checked box12134_3_gram172_checked

private def box12134_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram165_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_3_gram173_run0 : Option (Grid 12) := box12134_3_gram173_run0Rows.map Grid.ofRows
private theorem box12134_3_gram173_run0_eq : (box12134_3_gram165_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_3_gram173_run0 := by decide +kernel

private theorem box12134_3_gram173_run : box12134_3_gram165_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_3_gram173_run0 :=
  box12134_3_gram173_run0_eq

private def box12134_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram173_run0 0 0 9 10 (158156286363844) false).map Grid.toRows)
private def box12134_3_gram173_left : Option (Grid 12) := box12134_3_gram173_leftRows.map Grid.ofRows
private theorem box12134_3_gram173_left_eq : splitChild? row12134Orientation.signs box12134_3_gram173_run0 0 0 9 10 (158156286363844) false = box12134_3_gram173_left := by decide +kernel

private def box12134_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram173_run0 0 0 9 10 (158156286363844) true).map Grid.toRows)
private def box12134_3_gram173_right : Option (Grid 12) := box12134_3_gram173_rightRows.map Grid.ofRows
private theorem box12134_3_gram173_right_eq : splitChild? row12134Orientation.signs box12134_3_gram173_run0 0 0 9 10 (158156286363844) true = box12134_3_gram173_right := by decide +kernel

private theorem box12134_3_gram174_run : box12134_3_gram173_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram173_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram173_left

private def box12134_3_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram173_left 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram174_left : Option (Grid 12) := box12134_3_gram174_leftRows.map Grid.ofRows
private theorem box12134_3_gram174_left_eq : splitChild? row12134Orientation.signs box12134_3_gram173_left 0 0 3 9 (134601616162643) false = box12134_3_gram174_left := by decide +kernel

private def box12134_3_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram173_left 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram174_right : Option (Grid 12) := box12134_3_gram174_rightRows.map Grid.ofRows
private theorem box12134_3_gram174_right_eq : splitChild? row12134Orientation.signs box12134_3_gram173_left 0 0 3 9 (134601616162643) true = box12134_3_gram174_right := by decide +kernel

private def box12134_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram174_left.bind (run row12134Orientation.signs 15 0xa09490a3a093a073a943431090a4a39470848493a04340314310403143a9))).map Grid.toRows)
private def box12134_3_gram175_run0 : Option (Grid 12) := box12134_3_gram175_run0Rows.map Grid.ofRows
private theorem box12134_3_gram175_run0_eq : (box12134_3_gram174_left.bind (run row12134Orientation.signs 15 0xa09490a3a093a073a943431090a4a39470848493a04340314310403143a9)) = box12134_3_gram175_run0 := by decide +kernel

private theorem box12134_3_gram175_run : box12134_3_gram174_left.bind (run row12134Orientation.signs 15 0xa09490a3a093a073a943431090a4a39470848493a04340314310403143a9) = box12134_3_gram175_run0 :=
  box12134_3_gram175_run0_eq

def box12134_3_gram175 : Tree 12 := .close 15 0xa09490a3a093a073a943431090a4a39470848493a04340314310403143a9
private theorem box12134_3_gram175_checked : box12134_3_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram174_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram175_run (by decide +kernel)

private def box12134_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram174_right.bind (run row12134Orientation.signs 2 0x81939783))).map Grid.toRows)
private def box12134_3_gram176_run0 : Option (Grid 12) := box12134_3_gram176_run0Rows.map Grid.ofRows
private theorem box12134_3_gram176_run0_eq : (box12134_3_gram174_right.bind (run row12134Orientation.signs 2 0x81939783)) = box12134_3_gram176_run0 := by decide +kernel

private theorem box12134_3_gram176_run : box12134_3_gram174_right.bind (run row12134Orientation.signs 2 0x81939783) = box12134_3_gram176_run0 :=
  box12134_3_gram176_run0_eq

private def box12134_3_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram176_run0 0 0 3 10 (-40382935357843) false).map Grid.toRows)
private def box12134_3_gram176_left : Option (Grid 12) := box12134_3_gram176_leftRows.map Grid.ofRows
private theorem box12134_3_gram176_left_eq : splitChild? row12134Orientation.signs box12134_3_gram176_run0 0 0 3 10 (-40382935357843) false = box12134_3_gram176_left := by decide +kernel

private def box12134_3_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram176_run0 0 0 3 10 (-40382935357843) true).map Grid.toRows)
private def box12134_3_gram176_right : Option (Grid 12) := box12134_3_gram176_rightRows.map Grid.ofRows
private theorem box12134_3_gram176_right_eq : splitChild? row12134Orientation.signs box12134_3_gram176_run0 0 0 3 10 (-40382935357843) true = box12134_3_gram176_right := by decide +kernel

private def box12134_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram176_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893))).map Grid.toRows)
private def box12134_3_gram177_run0 : Option (Grid 12) := box12134_3_gram177_run0Rows.map Grid.ofRows
private theorem box12134_3_gram177_run0_eq : (box12134_3_gram176_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893)) = box12134_3_gram177_run0 := by decide +kernel

private theorem box12134_3_gram177_run : box12134_3_gram176_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893) = box12134_3_gram177_run0 :=
  box12134_3_gram177_run0_eq

def box12134_3_gram177 : Tree 12 := .close 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893
private theorem box12134_3_gram177_checked : box12134_3_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram176_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram177_run (by decide +kernel)

private def box12134_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram176_right.bind (run row12134Orientation.signs 8 0x94a3a9434310403143a94391917497a3))).map Grid.toRows)
private def box12134_3_gram178_run0 : Option (Grid 12) := box12134_3_gram178_run0Rows.map Grid.ofRows
private theorem box12134_3_gram178_run0_eq : (box12134_3_gram176_right.bind (run row12134Orientation.signs 8 0x94a3a9434310403143a94391917497a3)) = box12134_3_gram178_run0 := by decide +kernel

private theorem box12134_3_gram178_run : box12134_3_gram176_right.bind (run row12134Orientation.signs 8 0x94a3a9434310403143a94391917497a3) = box12134_3_gram178_run0 :=
  box12134_3_gram178_run0_eq

def box12134_3_gram178 : Tree 12 := .close 8 0x94a3a9434310403143a94391917497a3
private theorem box12134_3_gram178_checked : box12134_3_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram176_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram178_run (by decide +kernel)

def box12134_3_gram176 : Tree 12 := .split 2 0x81939783 3 10 (-40382935357843) box12134_3_gram177 box12134_3_gram178
private theorem box12134_3_gram176_checked : box12134_3_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram174_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram176_run box12134_3_gram176_left_eq box12134_3_gram176_right_eq box12134_3_gram177_checked box12134_3_gram178_checked

def box12134_3_gram174 : Tree 12 := .split 0 0x0 3 9 (134601616162643) box12134_3_gram175 box12134_3_gram176
private theorem box12134_3_gram174_checked : box12134_3_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram173_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram174_run box12134_3_gram174_left_eq box12134_3_gram174_right_eq box12134_3_gram175_checked box12134_3_gram176_checked

private def box12134_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram173_right.bind (run row12134Orientation.signs 13 0x4391403191744391973197a5a8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_3_gram179_run0 : Option (Grid 12) := box12134_3_gram179_run0Rows.map Grid.ofRows
private theorem box12134_3_gram179_run0_eq : (box12134_3_gram173_right.bind (run row12134Orientation.signs 13 0x4391403191744391973197a5a8959174973195ba97a491a4a194)) = box12134_3_gram179_run0 := by decide +kernel

private theorem box12134_3_gram179_run : box12134_3_gram173_right.bind (run row12134Orientation.signs 13 0x4391403191744391973197a5a8959174973195ba97a491a4a194) = box12134_3_gram179_run0 :=
  box12134_3_gram179_run0_eq

private def box12134_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram179_run0 0 0 3 9 (134601616162643) false).map Grid.toRows)
private def box12134_3_gram179_left : Option (Grid 12) := box12134_3_gram179_leftRows.map Grid.ofRows
private theorem box12134_3_gram179_left_eq : splitChild? row12134Orientation.signs box12134_3_gram179_run0 0 0 3 9 (134601616162643) false = box12134_3_gram179_left := by decide +kernel

private def box12134_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram179_run0 0 0 3 9 (134601616162643) true).map Grid.toRows)
private def box12134_3_gram179_right : Option (Grid 12) := box12134_3_gram179_rightRows.map Grid.ofRows
private theorem box12134_3_gram179_right_eq : splitChild? row12134Orientation.signs box12134_3_gram179_run0 0 0 3 9 (134601616162643) true = box12134_3_gram179_right := by decide +kernel

private def box12134_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram179_left.bind (run row12134Orientation.signs 32 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a0818741403143109174849381939783439187314031431040314310917481939783439184719731873140314310a194917481939783439187314031431091748193a09397839031))).map Grid.toRows)
private def box12134_3_gram180_run0 : Option (Grid 12) := box12134_3_gram180_run0Rows.map Grid.ofRows
private theorem box12134_3_gram180_run0_eq : (box12134_3_gram179_left.bind (run row12134Orientation.signs 32 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a0818741403143109174849381939783439187314031431040314310917481939783439184719731873140314310a194917481939783439187314031431091748193a09397839031)) = box12134_3_gram180_run0 := by decide +kernel

private def box12134_3_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram180_run0.bind (run row12134Orientation.signs 25 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a081874140314310))).map Grid.toRows)
private def box12134_3_gram180_run32 : Option (Grid 12) := box12134_3_gram180_run32Rows.map Grid.ofRows
private theorem box12134_3_gram180_run32_eq : (box12134_3_gram180_run0.bind (run row12134Orientation.signs 25 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a081874140314310)) = box12134_3_gram180_run32 := by decide +kernel

private theorem box12134_3_gram180_run : box12134_3_gram179_left.bind (run row12134Orientation.signs 57 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a0818741403143109174849381939783439187314031431040314310917481939783439184719731873140314310a194917481939783439187314031431091748193a09397839031) = box12134_3_gram180_run32 :=
  run_from_eq row12134Orientation.signs 32 25 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a0818741403143109174849381939783439187314031431040314310917481939783439184719731873140314310a194917481939783439187314031431091748193a09397839031 box12134_3_gram180_run0_eq (box12134_3_gram180_run32_eq)

def box12134_3_gram180 : Tree 12 := .close 57 0xa073a04343917081a0314031a3204310a210a194a0949143439190314031431091748193978391434391a0818741403143109174849381939783439187314031431040314310917481939783439184719731873140314310a194917481939783439187314031431091748193a09397839031
private theorem box12134_3_gram180_checked : box12134_3_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram179_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram180_run (by decide +kernel)

private def box12134_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram179_right.bind (run row12134Orientation.signs 32 0x90baa0b9b09590a4a094b08450a38493a983904190314031a8504310b4a99174978387a1a8914391a0314031a8504310b0a4a1949174978387a14391a081873140314310a1948193a09391834391903140314310))).map Grid.toRows)
private def box12134_3_gram181_run0 : Option (Grid 12) := box12134_3_gram181_run0Rows.map Grid.ofRows
private theorem box12134_3_gram181_run0_eq : (box12134_3_gram179_right.bind (run row12134Orientation.signs 32 0x90baa0b9b09590a4a094b08450a38493a983904190314031a8504310b4a99174978387a1a8914391a0314031a8504310b0a4a1949174978387a14391a081873140314310a1948193a09391834391903140314310)) = box12134_3_gram181_run0 := by decide +kernel

private def box12134_3_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram181_run0.bind (run row12134Orientation.signs 10 0x90baa0b9b09590a4a094b08450a38493a9839041))).map Grid.toRows)
private def box12134_3_gram181_run32 : Option (Grid 12) := box12134_3_gram181_run32Rows.map Grid.ofRows
private theorem box12134_3_gram181_run32_eq : (box12134_3_gram181_run0.bind (run row12134Orientation.signs 10 0x90baa0b9b09590a4a094b08450a38493a9839041)) = box12134_3_gram181_run32 := by decide +kernel

private theorem box12134_3_gram181_run : box12134_3_gram179_right.bind (run row12134Orientation.signs 42 0x90baa0b9b09590a4a094b08450a38493a983904190314031a8504310b4a99174978387a1a8914391a0314031a8504310b0a4a1949174978387a14391a081873140314310a1948193a09391834391903140314310) = box12134_3_gram181_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0x90baa0b9b09590a4a094b08450a38493a983904190314031a8504310b4a99174978387a1a8914391a0314031a8504310b0a4a1949174978387a14391a081873140314310a1948193a09391834391903140314310 box12134_3_gram181_run0_eq (box12134_3_gram181_run32_eq)

def box12134_3_gram181 : Tree 12 := .close 42 0x90baa0b9b09590a4a094b08450a38493a983904190314031a8504310b4a99174978387a1a8914391a0314031a8504310b0a4a1949174978387a14391a081873140314310a1948193a09391834391903140314310
private theorem box12134_3_gram181_checked : box12134_3_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram179_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram181_run (by decide +kernel)

def box12134_3_gram179 : Tree 12 := .split 13 0x4391403191744391973197a5a8959174973195ba97a491a4a194 3 9 (134601616162643) box12134_3_gram180 box12134_3_gram181
private theorem box12134_3_gram179_checked : box12134_3_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram179_run box12134_3_gram179_left_eq box12134_3_gram179_right_eq box12134_3_gram180_checked box12134_3_gram181_checked

def box12134_3_gram173 : Tree 12 := .split 2 0x87a3a073 9 10 (158156286363844) box12134_3_gram174 box12134_3_gram179
private theorem box12134_3_gram173_checked : box12134_3_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram165_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram173_run box12134_3_gram173_left_eq box12134_3_gram173_right_eq box12134_3_gram174_checked box12134_3_gram179_checked

def box12134_3_gram165 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box12134_3_gram166 box12134_3_gram173
private theorem box12134_3_gram165_checked : box12134_3_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram164_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram165_run box12134_3_gram165_left_eq box12134_3_gram165_right_eq box12134_3_gram166_checked box12134_3_gram173_checked

private def box12134_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram164_right.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_3_gram182_run0 : Option (Grid 12) := box12134_3_gram182_run0Rows.map Grid.ofRows
private theorem box12134_3_gram182_run0_eq : (box12134_3_gram164_right.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_3_gram182_run0 := by decide +kernel

private theorem box12134_3_gram182_run : box12134_3_gram164_right.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_3_gram182_run0 :=
  box12134_3_gram182_run0_eq

private def box12134_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram182_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box12134_3_gram182_left : Option (Grid 12) := box12134_3_gram182_leftRows.map Grid.ofRows
private theorem box12134_3_gram182_left_eq : splitChild? row12134Orientation.signs box12134_3_gram182_run0 0 0 3 10 (-63937605559043) false = box12134_3_gram182_left := by decide +kernel

private def box12134_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram182_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box12134_3_gram182_right : Option (Grid 12) := box12134_3_gram182_rightRows.map Grid.ofRows
private theorem box12134_3_gram182_right_eq : splitChild? row12134Orientation.signs box12134_3_gram182_run0 0 0 3 10 (-63937605559043) true = box12134_3_gram182_right := by decide +kernel

private def box12134_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram182_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983))).map Grid.toRows)
private def box12134_3_gram183_run0 : Option (Grid 12) := box12134_3_gram183_run0Rows.map Grid.ofRows
private theorem box12134_3_gram183_run0_eq : (box12134_3_gram182_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983)) = box12134_3_gram183_run0 := by decide +kernel

private theorem box12134_3_gram183_run : box12134_3_gram182_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983) = box12134_3_gram183_run0 :=
  box12134_3_gram183_run0_eq

private def box12134_3_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram183_run0 0 0 9 10 (153663983455527) false).map Grid.toRows)
private def box12134_3_gram183_left : Option (Grid 12) := box12134_3_gram183_leftRows.map Grid.ofRows
private theorem box12134_3_gram183_left_eq : splitChild? row12134Orientation.signs box12134_3_gram183_run0 0 0 9 10 (153663983455527) false = box12134_3_gram183_left := by decide +kernel

private def box12134_3_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram183_run0 0 0 9 10 (153663983455527) true).map Grid.toRows)
private def box12134_3_gram183_right : Option (Grid 12) := box12134_3_gram183_rightRows.map Grid.ofRows
private theorem box12134_3_gram183_right_eq : splitChild? row12134Orientation.signs box12134_3_gram183_run0 0 0 9 10 (153663983455527) true = box12134_3_gram183_right := by decide +kernel

private theorem box12134_3_gram184_run : box12134_3_gram183_left.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram183_left :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram183_left

private def box12134_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram183_left 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram184_left : Option (Grid 12) := box12134_3_gram184_leftRows.map Grid.ofRows
private theorem box12134_3_gram184_left_eq : splitChild? row12134Orientation.signs box12134_3_gram183_left 0 0 3 9 (181710956565044) false = box12134_3_gram184_left := by decide +kernel

private def box12134_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram183_left 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram184_right : Option (Grid 12) := box12134_3_gram184_rightRows.map Grid.ofRows
private theorem box12134_3_gram184_right_eq : splitChild? row12134Orientation.signs box12134_3_gram183_left 0 0 3 9 (181710956565044) true = box12134_3_gram184_right := by decide +kernel

private def box12134_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram184_left.bind (run row12134Orientation.signs 8 0x304143988471873187a3a89384938193))).map Grid.toRows)
private def box12134_3_gram185_run0 : Option (Grid 12) := box12134_3_gram185_run0Rows.map Grid.ofRows
private theorem box12134_3_gram185_run0_eq : (box12134_3_gram184_left.bind (run row12134Orientation.signs 8 0x304143988471873187a3a89384938193)) = box12134_3_gram185_run0 := by decide +kernel

private theorem box12134_3_gram185_run : box12134_3_gram184_left.bind (run row12134Orientation.signs 8 0x304143988471873187a3a89384938193) = box12134_3_gram185_run0 :=
  box12134_3_gram185_run0_eq

def box12134_3_gram185 : Tree 12 := .close 8 0x304143988471873187a3a89384938193
private theorem box12134_3_gram185_checked : box12134_3_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram184_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram185_run (by decide +kernel)

private def box12134_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram184_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_3_gram186_run0 : Option (Grid 12) := box12134_3_gram186_run0Rows.map Grid.ofRows
private theorem box12134_3_gram186_run0_eq : (box12134_3_gram184_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183)) = box12134_3_gram186_run0 := by decide +kernel

private theorem box12134_3_gram186_run : box12134_3_gram184_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183) = box12134_3_gram186_run0 :=
  box12134_3_gram186_run0_eq

def box12134_3_gram186 : Tree 12 := .close 10 0x87a1a8718731a810a19487a3a8938193a0939183
private theorem box12134_3_gram186_checked : box12134_3_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram184_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram186_run (by decide +kernel)

def box12134_3_gram184 : Tree 12 := .split 0 0x0 3 9 (181710956565044) box12134_3_gram185 box12134_3_gram186
private theorem box12134_3_gram184_checked : box12134_3_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram184_run box12134_3_gram184_left_eq box12134_3_gram184_right_eq box12134_3_gram185_checked box12134_3_gram186_checked

private def box12134_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram183_right.bind (run row12134Orientation.signs 15 0xa583a873a853875387a1879197419731a8b953a9539897a491a4a19491a3))).map Grid.toRows)
private def box12134_3_gram187_run0 : Option (Grid 12) := box12134_3_gram187_run0Rows.map Grid.ofRows
private theorem box12134_3_gram187_run0_eq : (box12134_3_gram183_right.bind (run row12134Orientation.signs 15 0xa583a873a853875387a1879197419731a8b953a9539897a491a4a19491a3)) = box12134_3_gram187_run0 := by decide +kernel

private theorem box12134_3_gram187_run : box12134_3_gram183_right.bind (run row12134Orientation.signs 15 0xa583a873a853875387a1879197419731a8b953a9539897a491a4a19491a3) = box12134_3_gram187_run0 :=
  box12134_3_gram187_run0_eq

def box12134_3_gram187 : Tree 12 := .close 15 0xa583a873a853875387a1879197419731a8b953a9539897a491a4a19491a3
private theorem box12134_3_gram187_checked : box12134_3_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram183_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram187_run (by decide +kernel)

def box12134_3_gram183 : Tree 12 := .split 4 0xa073708187a3a983 9 10 (153663983455527) box12134_3_gram184 box12134_3_gram187
private theorem box12134_3_gram183_checked : box12134_3_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram182_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram183_run box12134_3_gram183_left_eq box12134_3_gram183_right_eq box12134_3_gram184_checked box12134_3_gram187_checked

private def box12134_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram182_right.bind (run row12134Orientation.signs 3 0x87a3a983a073))).map Grid.toRows)
private def box12134_3_gram188_run0 : Option (Grid 12) := box12134_3_gram188_run0Rows.map Grid.ofRows
private theorem box12134_3_gram188_run0_eq : (box12134_3_gram182_right.bind (run row12134Orientation.signs 3 0x87a3a983a073)) = box12134_3_gram188_run0 := by decide +kernel

private theorem box12134_3_gram188_run : box12134_3_gram182_right.bind (run row12134Orientation.signs 3 0x87a3a983a073) = box12134_3_gram188_run0 :=
  box12134_3_gram188_run0_eq

private def box12134_3_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram188_run0 0 0 9 10 (157504780286418) false).map Grid.toRows)
private def box12134_3_gram188_left : Option (Grid 12) := box12134_3_gram188_leftRows.map Grid.ofRows
private theorem box12134_3_gram188_left_eq : splitChild? row12134Orientation.signs box12134_3_gram188_run0 0 0 9 10 (157504780286418) false = box12134_3_gram188_left := by decide +kernel

private def box12134_3_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram188_run0 0 0 9 10 (157504780286418) true).map Grid.toRows)
private def box12134_3_gram188_right : Option (Grid 12) := box12134_3_gram188_rightRows.map Grid.ofRows
private theorem box12134_3_gram188_right_eq : splitChild? row12134Orientation.signs box12134_3_gram188_run0 0 0 9 10 (157504780286418) true = box12134_3_gram188_right := by decide +kernel

private def box12134_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram188_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_3_gram189_run0 : Option (Grid 12) := box12134_3_gram189_run0Rows.map Grid.ofRows
private theorem box12134_3_gram189_run0_eq : (box12134_3_gram188_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_3_gram189_run0 := by decide +kernel

private theorem box12134_3_gram189_run : box12134_3_gram188_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_3_gram189_run0 :=
  box12134_3_gram189_run0_eq

private def box12134_3_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram189_run0 0 0 3 9 (181710956565044) false).map Grid.toRows)
private def box12134_3_gram189_left : Option (Grid 12) := box12134_3_gram189_leftRows.map Grid.ofRows
private theorem box12134_3_gram189_left_eq : splitChild? row12134Orientation.signs box12134_3_gram189_run0 0 0 3 9 (181710956565044) false = box12134_3_gram189_left := by decide +kernel

private def box12134_3_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram189_run0 0 0 3 9 (181710956565044) true).map Grid.toRows)
private def box12134_3_gram189_right : Option (Grid 12) := box12134_3_gram189_rightRows.map Grid.ofRows
private theorem box12134_3_gram189_right_eq : splitChild? row12134Orientation.signs box12134_3_gram189_run0 0 0 3 9 (181710956565044) true = box12134_3_gram189_right := by decide +kernel

private def box12134_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram189_left.bind (run row12134Orientation.signs 32 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031a850a130431064ba75a986a7a6976497b0a4b194a09491748193a0939783a89187914391973190314031a1949174978387914391974191749783873181939183))).map Grid.toRows)
private def box12134_3_gram190_run0 : Option (Grid 12) := box12134_3_gram190_run0Rows.map Grid.ofRows
private theorem box12134_3_gram190_run0_eq : (box12134_3_gram189_left.bind (run row12134Orientation.signs 32 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031a850a130431064ba75a986a7a6976497b0a4b194a09491748193a0939783a89187914391973190314031a1949174978387914391974191749783873181939183)) = box12134_3_gram190_run0 := by decide +kernel

private def box12134_3_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram190_run0.bind (run row12134Orientation.signs 17 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031))).map Grid.toRows)
private def box12134_3_gram190_run32 : Option (Grid 12) := box12134_3_gram190_run32Rows.map Grid.ofRows
private theorem box12134_3_gram190_run32_eq : (box12134_3_gram190_run0.bind (run row12134Orientation.signs 17 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031)) = box12134_3_gram190_run32 := by decide +kernel

private theorem box12134_3_gram190_run : box12134_3_gram189_left.bind (run row12134Orientation.signs 49 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031a850a130431064ba75a986a7a6976497b0a4b194a09491748193a0939783a89187914391973190314031a1949174978387914391974191749783873181939183) = box12134_3_gram190_run32 :=
  run_from_eq row12134Orientation.signs 32 17 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031a850a130431064ba75a986a7a6976497b0a4b194a09491748193a0939783a89187914391973190314031a1949174978387914391974191749783873181939183 box12134_3_gram190_run0_eq (box12134_3_gram190_run32_eq)

def box12134_3_gram190 : Tree 12 := .close 49 0xa320a210a0b9b076b765b094a094b084608484937093b8a143918471904190314031a850a130431064ba75a986a7a6976497b0a4b194a09491748193a0939783a89187914391973190314031a1949174978387914391974191749783873181939183
private theorem box12134_3_gram190_checked : box12134_3_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram189_left = true :=
  Tree.checkToFrom_close_eq box12134_3_gram190_run (by decide +kernel)

private def box12134_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram189_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183))).map Grid.toRows)
private def box12134_3_gram191_run0 : Option (Grid 12) := box12134_3_gram191_run0Rows.map Grid.ofRows
private theorem box12134_3_gram191_run0_eq : (box12134_3_gram189_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183)) = box12134_3_gram191_run0 := by decide +kernel

private theorem box12134_3_gram191_run : box12134_3_gram189_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183) = box12134_3_gram191_run0 :=
  box12134_3_gram191_run0_eq

def box12134_3_gram191 : Tree 12 := .close 8 0x30a1a031a0939031a194917497839183
private theorem box12134_3_gram191_checked : box12134_3_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram189_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram191_run (by decide +kernel)

def box12134_3_gram189 : Tree 12 := .split 1 0xb4a9 3 9 (181710956565044) box12134_3_gram190 box12134_3_gram191
private theorem box12134_3_gram189_checked : box12134_3_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram188_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram189_run box12134_3_gram189_left_eq box12134_3_gram189_right_eq box12134_3_gram190_checked box12134_3_gram191_checked

private def box12134_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram188_right.bind (run row12134Orientation.signs 17 0xa320a2103210a081a871a04187314031a194917481a343919731a8b997a491a4a194))).map Grid.toRows)
private def box12134_3_gram192_run0 : Option (Grid 12) := box12134_3_gram192_run0Rows.map Grid.ofRows
private theorem box12134_3_gram192_run0_eq : (box12134_3_gram188_right.bind (run row12134Orientation.signs 17 0xa320a2103210a081a871a04187314031a194917481a343919731a8b997a491a4a194)) = box12134_3_gram192_run0 := by decide +kernel

private theorem box12134_3_gram192_run : box12134_3_gram188_right.bind (run row12134Orientation.signs 17 0xa320a2103210a081a871a04187314031a194917481a343919731a8b997a491a4a194) = box12134_3_gram192_run0 :=
  box12134_3_gram192_run0_eq

def box12134_3_gram192 : Tree 12 := .close 17 0xa320a2103210a081a871a04187314031a194917481a343919731a8b997a491a4a194
private theorem box12134_3_gram192_checked : box12134_3_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_3_gram192_run (by decide +kernel)

def box12134_3_gram188 : Tree 12 := .split 3 0x87a3a983a073 9 10 (157504780286418) box12134_3_gram189 box12134_3_gram192
private theorem box12134_3_gram188_checked : box12134_3_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram182_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram188_run box12134_3_gram188_left_eq box12134_3_gram188_right_eq box12134_3_gram189_checked box12134_3_gram192_checked

def box12134_3_gram182 : Tree 12 := .split 3 0x903181939183 3 10 (-63937605559043) box12134_3_gram183 box12134_3_gram188
private theorem box12134_3_gram182_checked : box12134_3_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram164_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram182_run box12134_3_gram182_left_eq box12134_3_gram182_right_eq box12134_3_gram183_checked box12134_3_gram188_checked

def box12134_3_gram164 : Tree 12 := .split 2 0x91a4a894 3 9 (158156286363844) box12134_3_gram165 box12134_3_gram182
private theorem box12134_3_gram164_checked : box12134_3_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram124_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram164_run box12134_3_gram164_left_eq box12134_3_gram164_right_eq box12134_3_gram165_checked box12134_3_gram182_checked

def box12134_3_gram124 : Tree 12 := .split 0 0x0 9 10 (111046945961443) box12134_3_gram125 box12134_3_gram164
theorem box12134_3_gram124_checked : box12134_3_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram92_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram124_run box12134_3_gram124_left_eq box12134_3_gram124_right_eq box12134_3_gram125_checked box12134_3_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
