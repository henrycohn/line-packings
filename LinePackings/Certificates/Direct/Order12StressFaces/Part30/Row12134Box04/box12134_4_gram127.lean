module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram126_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_4_gram127_run0 : Option (Grid 12) := box12134_4_gram127_run0Rows.map Grid.ofRows
private theorem box12134_4_gram127_run0_eq : (box12134_4_gram126_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_4_gram127_run0 := by decide +kernel

private theorem box12134_4_gram127_run : box12134_4_gram126_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_4_gram127_run0 :=
  box12134_4_gram127_run0_eq

private def box12134_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_run0 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram127_left : Option (Grid 12) := box12134_4_gram127_leftRows.map Grid.ofRows
private theorem box12134_4_gram127_left_eq : splitChild? row12134Orientation.signs box12134_4_gram127_run0 0 0 3 9 (158702531986860) false = box12134_4_gram127_left := by decide +kernel

private def box12134_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_run0 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram127_right : Option (Grid 12) := box12134_4_gram127_rightRows.map Grid.ofRows
private theorem box12134_4_gram127_right_eq : splitChild? row12134Orientation.signs box12134_4_gram127_run0 0 0 3 9 (158702531986860) true = box12134_4_gram127_right := by decide +kernel

private theorem box12134_4_gram128_run : box12134_4_gram127_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram127_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram127_left

private def box12134_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_left 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram128_left : Option (Grid 12) := box12134_4_gram128_leftRows.map Grid.ofRows
private theorem box12134_4_gram128_left_eq : splitChild? row12134Orientation.signs box12134_4_gram127_left 0 0 3 10 (-64837470614227) false = box12134_4_gram128_left := by decide +kernel

private def box12134_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_left 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram128_right : Option (Grid 12) := box12134_4_gram128_rightRows.map Grid.ofRows
private theorem box12134_4_gram128_right_eq : splitChild? row12134Orientation.signs box12134_4_gram127_left 0 0 3 10 (-64837470614227) true = box12134_4_gram128_right := by decide +kernel

private theorem box12134_4_gram129_run : box12134_4_gram128_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram128_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram128_left

private def box12134_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram128_left 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram129_left : Option (Grid 12) := box12134_4_gram129_leftRows.map Grid.ofRows
private theorem box12134_4_gram129_left_eq : splitChild? row12134Orientation.signs box12134_4_gram128_left 0 0 9 10 (64837470614226) false = box12134_4_gram129_left := by decide +kernel

private def box12134_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram128_left 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram129_right : Option (Grid 12) := box12134_4_gram129_rightRows.map Grid.ofRows
private theorem box12134_4_gram129_right_eq : splitChild? row12134Orientation.signs box12134_4_gram128_left 0 0 9 10 (64837470614226) true = box12134_4_gram129_right := by decide +kernel

private def box12134_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram129_left.bind (run row12134Orientation.signs 32 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_4_gram130_run0 : Option (Grid 12) := box12134_4_gram130_run0Rows.map Grid.ofRows
private theorem box12134_4_gram130_run0_eq : (box12134_4_gram129_left.bind (run row12134Orientation.signs 32 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4)) = box12134_4_gram130_run0 := by decide +kernel

private def box12134_4_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram130_run0.bind (run row12134Orientation.signs 32 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9))).map Grid.toRows)
private def box12134_4_gram130_run32 : Option (Grid 12) := box12134_4_gram130_run32Rows.map Grid.ofRows
private theorem box12134_4_gram130_run32_eq : (box12134_4_gram130_run0.bind (run row12134Orientation.signs 32 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9)) = box12134_4_gram130_run32 := by decide +kernel

private def box12134_4_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram130_run32.bind (run row12134Orientation.signs 19 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9))).map Grid.toRows)
private def box12134_4_gram130_run64 : Option (Grid 12) := box12134_4_gram130_run64Rows.map Grid.ofRows
private theorem box12134_4_gram130_run64_eq : (box12134_4_gram130_run32.bind (run row12134Orientation.signs 19 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9)) = box12134_4_gram130_run64 := by decide +kernel

private theorem box12134_4_gram130_run : box12134_4_gram129_left.bind (run row12134Orientation.signs 83 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4) = box12134_4_gram130_run64 :=
  run_from_eq row12134Orientation.signs 32 51 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4 box12134_4_gram130_run0_eq (run_from_eq row12134Orientation.signs 32 19 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9 box12134_4_gram130_run32_eq (box12134_4_gram130_run64_eq))

def box12134_4_gram130 : Tree 12 := .close 83 0x974343919341431074bab7a9b4a993a7a39791a49174a1b397a3978387914031431043bab3a9b3a7a397a9b4b1a491a4b794a1b38193978387914031431043bab4a9b3a7a197a9b4b1a491a4b794a1949174a1b381939783914340318740431043bab4a9b3a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b4b39440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4
private theorem box12134_4_gram130_checked : box12134_4_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram129_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram130_run (by decide +kernel)

private def box12134_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram129_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram131_run0 : Option (Grid 12) := box12134_4_gram131_run0Rows.map Grid.ofRows
private theorem box12134_4_gram131_run0_eq : (box12134_4_gram129_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram131_run0 := by decide +kernel

private theorem box12134_4_gram131_run : box12134_4_gram129_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram131_run0 :=
  box12134_4_gram131_run0_eq

private def box12134_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram131_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram131_left : Option (Grid 12) := box12134_4_gram131_leftRows.map Grid.ofRows
private theorem box12134_4_gram131_left_eq : splitChild? row12134Orientation.signs box12134_4_gram131_run0 0 0 3 9 (135236266643701) false = box12134_4_gram131_left := by decide +kernel

private def box12134_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram131_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram131_right : Option (Grid 12) := box12134_4_gram131_rightRows.map Grid.ofRows
private theorem box12134_4_gram131_right_eq : splitChild? row12134Orientation.signs box12134_4_gram131_run0 0 0 3 9 (135236266643701) true = box12134_4_gram131_right := by decide +kernel

private theorem box12134_4_gram132_run : box12134_4_gram131_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram131_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram131_left

private def box12134_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram131_left 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram132_left : Option (Grid 12) := box12134_4_gram132_leftRows.map Grid.ofRows
private theorem box12134_4_gram132_left_eq : splitChild? row12134Orientation.signs box12134_4_gram131_left 0 0 3 10 (-88303735957386) false = box12134_4_gram132_left := by decide +kernel

private def box12134_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram131_left 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram132_right : Option (Grid 12) := box12134_4_gram132_rightRows.map Grid.ofRows
private theorem box12134_4_gram132_right_eq : splitChild? row12134Orientation.signs box12134_4_gram131_left 0 0 3 10 (-88303735957386) true = box12134_4_gram132_right := by decide +kernel

private def box12134_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram132_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_4_gram133_run0 : Option (Grid 12) := box12134_4_gram133_run0Rows.map Grid.ofRows
private theorem box12134_4_gram133_run0_eq : (box12134_4_gram132_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893)) = box12134_4_gram133_run0 := by decide +kernel

private theorem box12134_4_gram133_run : box12134_4_gram132_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893) = box12134_4_gram133_run0 :=
  box12134_4_gram133_run0_eq

private def box12134_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram133_run0 0 0 9 10 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram133_left : Option (Grid 12) := box12134_4_gram133_leftRows.map Grid.ofRows
private theorem box12134_4_gram133_left_eq : splitChild? row12134Orientation.signs box12134_4_gram133_run0 0 0 9 10 (88303735957384) false = box12134_4_gram133_left := by decide +kernel

private def box12134_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram133_run0 0 0 9 10 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram133_right : Option (Grid 12) := box12134_4_gram133_rightRows.map Grid.ofRows
private theorem box12134_4_gram133_right_eq : splitChild? row12134Orientation.signs box12134_4_gram133_run0 0 0 9 10 (88303735957384) true = box12134_4_gram133_right := by decide +kernel

private def box12134_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram133_left.bind (run row12134Orientation.signs 7 0x31bab3a7a197b794b194917497a3))).map Grid.toRows)
private def box12134_4_gram134_run0 : Option (Grid 12) := box12134_4_gram134_run0Rows.map Grid.ofRows
private theorem box12134_4_gram134_run0_eq : (box12134_4_gram133_left.bind (run row12134Orientation.signs 7 0x31bab3a7a197b794b194917497a3)) = box12134_4_gram134_run0 := by decide +kernel

private theorem box12134_4_gram134_run : box12134_4_gram133_left.bind (run row12134Orientation.signs 7 0x31bab3a7a197b794b194917497a3) = box12134_4_gram134_run0 :=
  box12134_4_gram134_run0_eq

def box12134_4_gram134 : Tree 12 := .close 7 0x31bab3a7a197b794b194917497a3
private theorem box12134_4_gram134_checked : box12134_4_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram133_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram134_run (by decide +kernel)

private def box12134_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram133_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_4_gram135_run0 : Option (Grid 12) := box12134_4_gram135_run0Rows.map Grid.ofRows
private theorem box12134_4_gram135_run0_eq : (box12134_4_gram133_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_4_gram135_run0 := by decide +kernel

private theorem box12134_4_gram135_run : box12134_4_gram133_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_4_gram135_run0 :=
  box12134_4_gram135_run0_eq

def box12134_4_gram135 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_4_gram135_checked : box12134_4_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram135_run (by decide +kernel)

def box12134_4_gram133 : Tree 12 := .split 7 0x97bab79497839183817387a3a893 9 10 (88303735957384) box12134_4_gram134 box12134_4_gram135
private theorem box12134_4_gram133_checked : box12134_4_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram133_run box12134_4_gram133_left_eq box12134_4_gram133_right_eq box12134_4_gram134_checked box12134_4_gram135_checked

private def box12134_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram132_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_4_gram136_run0 : Option (Grid 12) := box12134_4_gram136_run0Rows.map Grid.ofRows
private theorem box12134_4_gram136_run0_eq : (box12134_4_gram132_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893)) = box12134_4_gram136_run0 := by decide +kernel

private theorem box12134_4_gram136_run : box12134_4_gram132_right.bind (run row12134Orientation.signs 9 0x304143b9b3a7b794b394978343a987a3a893) = box12134_4_gram136_run0 :=
  box12134_4_gram136_run0_eq

def box12134_4_gram136 : Tree 12 := .close 9 0x304143b9b3a7b794b394978343a987a3a893
private theorem box12134_4_gram136_checked : box12134_4_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram136_run (by decide +kernel)

def box12134_4_gram132 : Tree 12 := .split 0 0x0 3 10 (-88303735957386) box12134_4_gram133 box12134_4_gram136
private theorem box12134_4_gram132_checked : box12134_4_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram132_run box12134_4_gram132_left_eq box12134_4_gram132_right_eq box12134_4_gram133_checked box12134_4_gram136_checked

private def box12134_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram131_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_4_gram137_run0 : Option (Grid 12) := box12134_4_gram137_run0Rows.map Grid.ofRows
private theorem box12134_4_gram137_run0_eq : (box12134_4_gram131_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_4_gram137_run0 := by decide +kernel

private theorem box12134_4_gram137_run : box12134_4_gram131_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_4_gram137_run0 :=
  box12134_4_gram137_run0_eq

private def box12134_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram137_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram137_left : Option (Grid 12) := box12134_4_gram137_leftRows.map Grid.ofRows
private theorem box12134_4_gram137_left_eq : splitChild? row12134Orientation.signs box12134_4_gram137_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram137_left := by decide +kernel

private def box12134_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram137_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram137_right : Option (Grid 12) := box12134_4_gram137_rightRows.map Grid.ofRows
private theorem box12134_4_gram137_right_eq : splitChild? row12134Orientation.signs box12134_4_gram137_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram137_right := by decide +kernel

private def box12134_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram137_left.bind (run row12134Orientation.signs 21 0x80748473874384718741403184904310439890a484714031439890a38173a0737081847143a787a3a893))).map Grid.toRows)
private def box12134_4_gram138_run0 : Option (Grid 12) := box12134_4_gram138_run0Rows.map Grid.ofRows
private theorem box12134_4_gram138_run0_eq : (box12134_4_gram137_left.bind (run row12134Orientation.signs 21 0x80748473874384718741403184904310439890a484714031439890a38173a0737081847143a787a3a893)) = box12134_4_gram138_run0 := by decide +kernel

private theorem box12134_4_gram138_run : box12134_4_gram137_left.bind (run row12134Orientation.signs 21 0x80748473874384718741403184904310439890a484714031439890a38173a0737081847143a787a3a893) = box12134_4_gram138_run0 :=
  box12134_4_gram138_run0_eq

def box12134_4_gram138 : Tree 12 := .close 21 0x80748473874384718741403184904310439890a484714031439890a38173a0737081847143a787a3a893
private theorem box12134_4_gram138_checked : box12134_4_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram137_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram138_run (by decide +kernel)

private def box12134_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram137_right.bind (run row12134Orientation.signs 6 0x97bab7949783a07387a3a893))).map Grid.toRows)
private def box12134_4_gram139_run0 : Option (Grid 12) := box12134_4_gram139_run0Rows.map Grid.ofRows
private theorem box12134_4_gram139_run0_eq : (box12134_4_gram137_right.bind (run row12134Orientation.signs 6 0x97bab7949783a07387a3a893)) = box12134_4_gram139_run0 := by decide +kernel

private theorem box12134_4_gram139_run : box12134_4_gram137_right.bind (run row12134Orientation.signs 6 0x97bab7949783a07387a3a893) = box12134_4_gram139_run0 :=
  box12134_4_gram139_run0_eq

private def box12134_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram139_run0 0 0 9 10 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram139_left : Option (Grid 12) := box12134_4_gram139_leftRows.map Grid.ofRows
private theorem box12134_4_gram139_left_eq : splitChild? row12134Orientation.signs box12134_4_gram139_run0 0 0 9 10 (88303735957384) false = box12134_4_gram139_left := by decide +kernel

private def box12134_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram139_run0 0 0 9 10 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram139_right : Option (Grid 12) := box12134_4_gram139_rightRows.map Grid.ofRows
private theorem box12134_4_gram139_right_eq : splitChild? row12134Orientation.signs box12134_4_gram139_run0 0 0 9 10 (88303735957384) true = box12134_4_gram139_right := by decide +kernel

private def box12134_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram139_left.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a0734391709190419731403143a9917497a390a3))).map Grid.toRows)
private def box12134_4_gram140_run0 : Option (Grid 12) := box12134_4_gram140_run0Rows.map Grid.ofRows
private theorem box12134_4_gram140_run0_eq : (box12134_4_gram139_left.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a0734391709190419731403143a9917497a390a3)) = box12134_4_gram140_run0 := by decide +kernel

private theorem box12134_4_gram140_run : box12134_4_gram139_left.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a0734391709190419731403143a9917497a390a3) = box12134_4_gram140_run0 :=
  box12134_4_gram140_run0_eq

def box12134_4_gram140 : Tree 12 := .close 14 0x431040a9a09490a3a0734391709190419731403143a9917497a390a3
private theorem box12134_4_gram140_checked : box12134_4_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram139_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram140_run (by decide +kernel)

private def box12134_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram139_right.bind (run row12134Orientation.signs 13 0xa09490a3a073a0434031431090a470848493403143a987a3a893))).map Grid.toRows)
private def box12134_4_gram141_run0 : Option (Grid 12) := box12134_4_gram141_run0Rows.map Grid.ofRows
private theorem box12134_4_gram141_run0_eq : (box12134_4_gram139_right.bind (run row12134Orientation.signs 13 0xa09490a3a073a0434031431090a470848493403143a987a3a893)) = box12134_4_gram141_run0 := by decide +kernel

private theorem box12134_4_gram141_run : box12134_4_gram139_right.bind (run row12134Orientation.signs 13 0xa09490a3a073a0434031431090a470848493403143a987a3a893) = box12134_4_gram141_run0 :=
  box12134_4_gram141_run0_eq

def box12134_4_gram141 : Tree 12 := .close 13 0xa09490a3a073a0434031431090a470848493403143a987a3a893
private theorem box12134_4_gram141_checked : box12134_4_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram139_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram141_run (by decide +kernel)

def box12134_4_gram139 : Tree 12 := .split 6 0x97bab7949783a07387a3a893 9 10 (88303735957384) box12134_4_gram140 box12134_4_gram141
private theorem box12134_4_gram139_checked : box12134_4_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram139_run box12134_4_gram139_left_eq box12134_4_gram139_right_eq box12134_4_gram140_checked box12134_4_gram141_checked

def box12134_4_gram137 : Tree 12 := .split 1 0x8193 3 10 (-88303735957386) box12134_4_gram138 box12134_4_gram139
private theorem box12134_4_gram137_checked : box12134_4_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram131_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram137_run box12134_4_gram137_left_eq box12134_4_gram137_right_eq box12134_4_gram138_checked box12134_4_gram139_checked

def box12134_4_gram131 : Tree 12 := .split 1 0xb4a9 3 9 (135236266643701) box12134_4_gram132 box12134_4_gram137
private theorem box12134_4_gram131_checked : box12134_4_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram129_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram131_run box12134_4_gram131_left_eq box12134_4_gram131_right_eq box12134_4_gram132_checked box12134_4_gram137_checked

def box12134_4_gram129 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram130 box12134_4_gram131
private theorem box12134_4_gram129_checked : box12134_4_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram128_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram129_run box12134_4_gram129_left_eq box12134_4_gram129_right_eq box12134_4_gram130_checked box12134_4_gram131_checked

private theorem box12134_4_gram142_run : box12134_4_gram128_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram128_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram128_right

private def box12134_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram128_right 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram142_left : Option (Grid 12) := box12134_4_gram142_leftRows.map Grid.ofRows
private theorem box12134_4_gram142_left_eq : splitChild? row12134Orientation.signs box12134_4_gram128_right 0 0 9 10 (64837470614226) false = box12134_4_gram142_left := by decide +kernel

private def box12134_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram128_right 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram142_right : Option (Grid 12) := box12134_4_gram142_rightRows.map Grid.ofRows
private theorem box12134_4_gram142_right_eq : splitChild? row12134Orientation.signs box12134_4_gram128_right 0 0 9 10 (64837470614226) true = box12134_4_gram142_right := by decide +kernel

private def box12134_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram142_left.bind (run row12134Orientation.signs 23 0xba434310b3a7b794b394a3944031431043a9a9b44031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_4_gram143_run0 : Option (Grid 12) := box12134_4_gram143_run0Rows.map Grid.ofRows
private theorem box12134_4_gram143_run0_eq : (box12134_4_gram142_left.bind (run row12134Orientation.signs 23 0xba434310b3a7b794b394a3944031431043a9a9b44031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893)) = box12134_4_gram143_run0 := by decide +kernel

private theorem box12134_4_gram143_run : box12134_4_gram142_left.bind (run row12134Orientation.signs 23 0xba434310b3a7b794b394a3944031431043a9a9b44031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893) = box12134_4_gram143_run0 :=
  box12134_4_gram143_run0_eq

def box12134_4_gram143 : Tree 12 := .close 23 0xba434310b3a7b794b394a3944031431043a9a9b44031b4a943a9a9b44391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_4_gram143_checked : box12134_4_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram143_run (by decide +kernel)

private def box12134_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram142_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram144_run0 : Option (Grid 12) := box12134_4_gram144_run0Rows.map Grid.ofRows
private theorem box12134_4_gram144_run0_eq : (box12134_4_gram142_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram144_run0 := by decide +kernel

private theorem box12134_4_gram144_run : box12134_4_gram142_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram144_run0 :=
  box12134_4_gram144_run0_eq

private def box12134_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram144_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram144_left : Option (Grid 12) := box12134_4_gram144_leftRows.map Grid.ofRows
private theorem box12134_4_gram144_left_eq : splitChild? row12134Orientation.signs box12134_4_gram144_run0 0 0 3 9 (135236266643701) false = box12134_4_gram144_left := by decide +kernel

private def box12134_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram144_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram144_right : Option (Grid 12) := box12134_4_gram144_rightRows.map Grid.ofRows
private theorem box12134_4_gram144_right_eq : splitChild? row12134Orientation.signs box12134_4_gram144_run0 0 0 3 9 (135236266643701) true = box12134_4_gram144_right := by decide +kernel

private theorem box12134_4_gram145_run : box12134_4_gram144_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram144_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram144_left

private def box12134_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram144_left 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram145_left : Option (Grid 12) := box12134_4_gram145_leftRows.map Grid.ofRows
private theorem box12134_4_gram145_left_eq : splitChild? row12134Orientation.signs box12134_4_gram144_left 0 0 3 10 (-41371205271069) false = box12134_4_gram145_left := by decide +kernel

private def box12134_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram144_left 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram145_right : Option (Grid 12) := box12134_4_gram145_rightRows.map Grid.ofRows
private theorem box12134_4_gram145_right_eq : splitChild? row12134Orientation.signs box12134_4_gram144_left 0 0 3 10 (-41371205271069) true = box12134_4_gram145_right := by decide +kernel

private def box12134_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram145_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_4_gram146_run0 : Option (Grid 12) := box12134_4_gram146_run0Rows.map Grid.ofRows
private theorem box12134_4_gram146_run0_eq : (box12134_4_gram145_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893)) = box12134_4_gram146_run0 := by decide +kernel

private theorem box12134_4_gram146_run : box12134_4_gram145_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893) = box12134_4_gram146_run0 :=
  box12134_4_gram146_run0_eq

def box12134_4_gram146 : Tree 12 := .close 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893
private theorem box12134_4_gram146_checked : box12134_4_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram145_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram146_run (by decide +kernel)

private def box12134_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram145_right.bind (run row12134Orientation.signs 13 0x431043bab3a7b394a39440314310b7949783403143a943a787a3))).map Grid.toRows)
private def box12134_4_gram147_run0 : Option (Grid 12) := box12134_4_gram147_run0Rows.map Grid.ofRows
private theorem box12134_4_gram147_run0_eq : (box12134_4_gram145_right.bind (run row12134Orientation.signs 13 0x431043bab3a7b394a39440314310b7949783403143a943a787a3)) = box12134_4_gram147_run0 := by decide +kernel

private theorem box12134_4_gram147_run : box12134_4_gram145_right.bind (run row12134Orientation.signs 13 0x431043bab3a7b394a39440314310b7949783403143a943a787a3) = box12134_4_gram147_run0 :=
  box12134_4_gram147_run0_eq

def box12134_4_gram147 : Tree 12 := .close 13 0x431043bab3a7b394a39440314310b7949783403143a943a787a3
private theorem box12134_4_gram147_checked : box12134_4_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram147_run (by decide +kernel)

def box12134_4_gram145 : Tree 12 := .split 0 0x0 3 10 (-41371205271069) box12134_4_gram146 box12134_4_gram147
private theorem box12134_4_gram145_checked : box12134_4_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram145_run box12134_4_gram145_left_eq box12134_4_gram145_right_eq box12134_4_gram146_checked box12134_4_gram147_checked

private def box12134_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram144_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_4_gram148_run0 : Option (Grid 12) := box12134_4_gram148_run0Rows.map Grid.ofRows
private theorem box12134_4_gram148_run0_eq : (box12134_4_gram144_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_4_gram148_run0 := by decide +kernel

private theorem box12134_4_gram148_run : box12134_4_gram144_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_4_gram148_run0 :=
  box12134_4_gram148_run0_eq

private def box12134_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram148_run0 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram148_left : Option (Grid 12) := box12134_4_gram148_leftRows.map Grid.ofRows
private theorem box12134_4_gram148_left_eq : splitChild? row12134Orientation.signs box12134_4_gram148_run0 0 0 3 10 (-41371205271069) false = box12134_4_gram148_left := by decide +kernel

private def box12134_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram148_run0 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram148_right : Option (Grid 12) := box12134_4_gram148_rightRows.map Grid.ofRows
private theorem box12134_4_gram148_right_eq : splitChild? row12134Orientation.signs box12134_4_gram148_run0 0 0 3 10 (-41371205271069) true = box12134_4_gram148_right := by decide +kernel

private def box12134_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram148_left.bind (run row12134Orientation.signs 25 0xa07370434031431043bab3a9b394a094a09390414031431090a3a0737081403181934391917497bab3a7b794978387a3a893))).map Grid.toRows)
private def box12134_4_gram149_run0 : Option (Grid 12) := box12134_4_gram149_run0Rows.map Grid.ofRows
private theorem box12134_4_gram149_run0_eq : (box12134_4_gram148_left.bind (run row12134Orientation.signs 25 0xa07370434031431043bab3a9b394a094a09390414031431090a3a0737081403181934391917497bab3a7b794978387a3a893)) = box12134_4_gram149_run0 := by decide +kernel

private theorem box12134_4_gram149_run : box12134_4_gram148_left.bind (run row12134Orientation.signs 25 0xa07370434031431043bab3a9b394a094a09390414031431090a3a0737081403181934391917497bab3a7b794978387a3a893) = box12134_4_gram149_run0 :=
  box12134_4_gram149_run0_eq

def box12134_4_gram149 : Tree 12 := .close 25 0xa07370434031431043bab3a9b394a094a09390414031431090a3a0737081403181934391917497bab3a7b794978387a3a893
private theorem box12134_4_gram149_checked : box12134_4_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram149_run (by decide +kernel)

private def box12134_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram148_right.bind (run row12134Orientation.signs 11 0xa394a94343104031431043a94391403143a7917497a3))).map Grid.toRows)
private def box12134_4_gram150_run0 : Option (Grid 12) := box12134_4_gram150_run0Rows.map Grid.ofRows
private theorem box12134_4_gram150_run0_eq : (box12134_4_gram148_right.bind (run row12134Orientation.signs 11 0xa394a94343104031431043a94391403143a7917497a3)) = box12134_4_gram150_run0 := by decide +kernel

private theorem box12134_4_gram150_run : box12134_4_gram148_right.bind (run row12134Orientation.signs 11 0xa394a94343104031431043a94391403143a7917497a3) = box12134_4_gram150_run0 :=
  box12134_4_gram150_run0_eq

def box12134_4_gram150 : Tree 12 := .close 11 0xa394a94343104031431043a94391403143a7917497a3
private theorem box12134_4_gram150_checked : box12134_4_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram150_run (by decide +kernel)

def box12134_4_gram148 : Tree 12 := .split 3 0x978387a3a893 3 10 (-41371205271069) box12134_4_gram149 box12134_4_gram150
private theorem box12134_4_gram148_checked : box12134_4_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram148_run box12134_4_gram148_left_eq box12134_4_gram148_right_eq box12134_4_gram149_checked box12134_4_gram150_checked

def box12134_4_gram144 : Tree 12 := .split 1 0xb4a9 3 9 (135236266643701) box12134_4_gram145 box12134_4_gram148
private theorem box12134_4_gram144_checked : box12134_4_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram142_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram144_run box12134_4_gram144_left_eq box12134_4_gram144_right_eq box12134_4_gram145_checked box12134_4_gram148_checked

def box12134_4_gram142 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram143 box12134_4_gram144
private theorem box12134_4_gram142_checked : box12134_4_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram142_run box12134_4_gram142_left_eq box12134_4_gram142_right_eq box12134_4_gram143_checked box12134_4_gram144_checked

def box12134_4_gram128 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box12134_4_gram129 box12134_4_gram142
private theorem box12134_4_gram128_checked : box12134_4_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram128_run box12134_4_gram128_left_eq box12134_4_gram128_right_eq box12134_4_gram129_checked box12134_4_gram142_checked

private theorem box12134_4_gram151_run : box12134_4_gram127_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram127_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram127_right

private def box12134_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_right 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram151_left : Option (Grid 12) := box12134_4_gram151_leftRows.map Grid.ofRows
private theorem box12134_4_gram151_left_eq : splitChild? row12134Orientation.signs box12134_4_gram127_right 0 0 3 10 (-64837470614227) false = box12134_4_gram151_left := by decide +kernel

private def box12134_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram127_right 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram151_right : Option (Grid 12) := box12134_4_gram151_rightRows.map Grid.ofRows
private theorem box12134_4_gram151_right_eq : splitChild? row12134Orientation.signs box12134_4_gram127_right 0 0 3 10 (-64837470614227) true = box12134_4_gram151_right := by decide +kernel

private theorem box12134_4_gram152_run : box12134_4_gram151_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram151_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram151_left

private def box12134_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram151_left 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram152_left : Option (Grid 12) := box12134_4_gram152_leftRows.map Grid.ofRows
private theorem box12134_4_gram152_left_eq : splitChild? row12134Orientation.signs box12134_4_gram151_left 0 0 9 10 (64837470614226) false = box12134_4_gram152_left := by decide +kernel

private def box12134_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram151_left 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram152_right : Option (Grid 12) := box12134_4_gram152_rightRows.map Grid.ofRows
private theorem box12134_4_gram152_right_eq : splitChild? row12134Orientation.signs box12134_4_gram151_left 0 0 9 10 (64837470614226) true = box12134_4_gram152_right := by decide +kernel

private def box12134_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram152_left.bind (run row12134Orientation.signs 7 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_4_gram153_run0 : Option (Grid 12) := box12134_4_gram153_run0Rows.map Grid.ofRows
private theorem box12134_4_gram153_run0_eq : (box12134_4_gram152_left.bind (run row12134Orientation.signs 7 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_4_gram153_run0 := by decide +kernel

private theorem box12134_4_gram153_run : box12134_4_gram152_left.bind (run row12134Orientation.signs 7 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_4_gram153_run0 :=
  box12134_4_gram153_run0_eq

private def box12134_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram153_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram153_left : Option (Grid 12) := box12134_4_gram153_leftRows.map Grid.ofRows
private theorem box12134_4_gram153_left_eq : splitChild? row12134Orientation.signs box12134_4_gram153_run0 0 0 3 9 (182168797330018) false = box12134_4_gram153_left := by decide +kernel

private def box12134_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram153_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram153_right : Option (Grid 12) := box12134_4_gram153_rightRows.map Grid.ofRows
private theorem box12134_4_gram153_right_eq : splitChild? row12134Orientation.signs box12134_4_gram153_run0 0 0 3 9 (182168797330018) true = box12134_4_gram153_right := by decide +kernel

private def box12134_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram153_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183))).map Grid.toRows)
private def box12134_4_gram154_run0 : Option (Grid 12) := box12134_4_gram154_run0Rows.map Grid.ofRows
private theorem box12134_4_gram154_run0_eq : (box12134_4_gram153_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183)) = box12134_4_gram154_run0 := by decide +kernel

private theorem box12134_4_gram154_run : box12134_4_gram153_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183) = box12134_4_gram154_run0 :=
  box12134_4_gram154_run0_eq

private def box12134_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram154_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram154_left : Option (Grid 12) := box12134_4_gram154_leftRows.map Grid.ofRows
private theorem box12134_4_gram154_left_eq : splitChild? row12134Orientation.signs box12134_4_gram154_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram154_left := by decide +kernel

private def box12134_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram154_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram154_right : Option (Grid 12) := box12134_4_gram154_rightRows.map Grid.ofRows
private theorem box12134_4_gram154_right_eq : splitChild? row12134Orientation.signs box12134_4_gram154_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram154_right := by decide +kernel

private def box12134_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram154_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3))).map Grid.toRows)
private def box12134_4_gram155_run0 : Option (Grid 12) := box12134_4_gram155_run0Rows.map Grid.ofRows
private theorem box12134_4_gram155_run0_eq : (box12134_4_gram154_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3)) = box12134_4_gram155_run0 := by decide +kernel

private theorem box12134_4_gram155_run : box12134_4_gram154_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3) = box12134_4_gram155_run0 :=
  box12134_4_gram155_run0_eq

def box12134_4_gram155 : Tree 12 := .close 9 0xa09490a3a073a04390437081403143a987a3
private theorem box12134_4_gram155_checked : box12134_4_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram154_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram155_run (by decide +kernel)

private def box12134_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram154_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_4_gram156_run0 : Option (Grid 12) := box12134_4_gram156_run0Rows.map Grid.ofRows
private theorem box12134_4_gram156_run0_eq : (box12134_4_gram154_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_4_gram156_run0 := by decide +kernel

private theorem box12134_4_gram156_run : box12134_4_gram154_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_4_gram156_run0 :=
  box12134_4_gram156_run0_eq

def box12134_4_gram156 : Tree 12 := .close 2 0x304143a9
private theorem box12134_4_gram156_checked : box12134_4_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram156_run (by decide +kernel)

def box12134_4_gram154 : Tree 12 := .split 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183 3 10 (-88303735957386) box12134_4_gram155 box12134_4_gram156
private theorem box12134_4_gram154_checked : box12134_4_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram154_run box12134_4_gram154_left_eq box12134_4_gram154_right_eq box12134_4_gram155_checked box12134_4_gram156_checked

private def box12134_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram153_right.bind (run row12134Orientation.signs 19 0xa397a9b4978397a18791b4a971a9a197a1949174978397a197418731a9b4a194819397839183))).map Grid.toRows)
private def box12134_4_gram157_run0 : Option (Grid 12) := box12134_4_gram157_run0Rows.map Grid.ofRows
private theorem box12134_4_gram157_run0_eq : (box12134_4_gram153_right.bind (run row12134Orientation.signs 19 0xa397a9b4978397a18791b4a971a9a197a1949174978397a197418731a9b4a194819397839183)) = box12134_4_gram157_run0 := by decide +kernel

private theorem box12134_4_gram157_run : box12134_4_gram153_right.bind (run row12134Orientation.signs 19 0xa397a9b4978397a18791b4a971a9a197a1949174978397a197418731a9b4a194819397839183) = box12134_4_gram157_run0 :=
  box12134_4_gram157_run0_eq

def box12134_4_gram157 : Tree 12 := .close 19 0xa397a9b4978397a18791b4a971a9a197a1949174978397a197418731a9b4a194819397839183
private theorem box12134_4_gram157_checked : box12134_4_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram153_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram157_run (by decide +kernel)

def box12134_4_gram153 : Tree 12 := .split 7 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (182168797330018) box12134_4_gram154 box12134_4_gram157
private theorem box12134_4_gram153_checked : box12134_4_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram153_run box12134_4_gram153_left_eq box12134_4_gram153_right_eq box12134_4_gram154_checked box12134_4_gram157_checked

private theorem box12134_4_gram158_run : box12134_4_gram152_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram152_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram152_right

private def box12134_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram152_right 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram158_left : Option (Grid 12) := box12134_4_gram158_leftRows.map Grid.ofRows
private theorem box12134_4_gram158_left_eq : splitChild? row12134Orientation.signs box12134_4_gram152_right 0 0 3 9 (182168797330018) false = box12134_4_gram158_left := by decide +kernel

private def box12134_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram152_right 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram158_right : Option (Grid 12) := box12134_4_gram158_rightRows.map Grid.ofRows
private theorem box12134_4_gram158_right_eq : splitChild? row12134Orientation.signs box12134_4_gram152_right 0 0 3 9 (182168797330018) true = box12134_4_gram158_right := by decide +kernel

private def box12134_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram158_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_4_gram159_run0 : Option (Grid 12) := box12134_4_gram159_run0Rows.map Grid.ofRows
private theorem box12134_4_gram159_run0_eq : (box12134_4_gram158_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_4_gram159_run0 := by decide +kernel

private theorem box12134_4_gram159_run : box12134_4_gram158_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_4_gram159_run0 :=
  box12134_4_gram159_run0_eq

private def box12134_4_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram159_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram159_left : Option (Grid 12) := box12134_4_gram159_leftRows.map Grid.ofRows
private theorem box12134_4_gram159_left_eq : splitChild? row12134Orientation.signs box12134_4_gram159_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram159_left := by decide +kernel

private def box12134_4_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram159_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram159_right : Option (Grid 12) := box12134_4_gram159_rightRows.map Grid.ofRows
private theorem box12134_4_gram159_right_eq : splitChild? row12134Orientation.signs box12134_4_gram159_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram159_right := by decide +kernel

private def box12134_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram159_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_4_gram160_run0 : Option (Grid 12) := box12134_4_gram160_run0Rows.map Grid.ofRows
private theorem box12134_4_gram160_run0_eq : (box12134_4_gram159_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_4_gram160_run0 := by decide +kernel

private theorem box12134_4_gram160_run : box12134_4_gram159_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_4_gram160_run0 :=
  box12134_4_gram160_run0_eq

def box12134_4_gram160 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_4_gram160_checked : box12134_4_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram160_run (by decide +kernel)

private theorem box12134_4_gram161_run : box12134_4_gram159_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram159_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram159_right

private def box12134_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram159_right 0 0 9 10 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram161_left : Option (Grid 12) := box12134_4_gram161_leftRows.map Grid.ofRows
private theorem box12134_4_gram161_left_eq : splitChild? row12134Orientation.signs box12134_4_gram159_right 0 0 9 10 (88303735957384) false = box12134_4_gram161_left := by decide +kernel

private def box12134_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram159_right 0 0 9 10 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram161_right : Option (Grid 12) := box12134_4_gram161_rightRows.map Grid.ofRows
private theorem box12134_4_gram161_right_eq : splitChild? row12134Orientation.signs box12134_4_gram159_right 0 0 9 10 (88303735957384) true = box12134_4_gram161_right := by decide +kernel

private def box12134_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram161_left.bind (run row12134Orientation.signs 25 0xa093a073709190419031403143a9917497a397838791439143109174978340819741403184b9b8a9b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_4_gram162_run0 : Option (Grid 12) := box12134_4_gram162_run0Rows.map Grid.ofRows
private theorem box12134_4_gram162_run0_eq : (box12134_4_gram161_left.bind (run row12134Orientation.signs 25 0xa093a073709190419031403143a9917497a397838791439143109174978340819741403184b9b8a9b4a943a997a487a3a893)) = box12134_4_gram162_run0 := by decide +kernel

private theorem box12134_4_gram162_run : box12134_4_gram161_left.bind (run row12134Orientation.signs 25 0xa093a073709190419031403143a9917497a397838791439143109174978340819741403184b9b8a9b4a943a997a487a3a893) = box12134_4_gram162_run0 :=
  box12134_4_gram162_run0_eq

def box12134_4_gram162 : Tree 12 := .close 25 0xa093a073709190419031403143a9917497a397838791439143109174978340819741403184b9b8a9b4a943a997a487a3a893
private theorem box12134_4_gram162_checked : box12134_4_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram161_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram162_run (by decide +kernel)

private def box12134_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram161_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893))).map Grid.toRows)
private def box12134_4_gram163_run0 : Option (Grid 12) := box12134_4_gram163_run0Rows.map Grid.ofRows
private theorem box12134_4_gram163_run0_eq : (box12134_4_gram161_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893)) = box12134_4_gram163_run0 := by decide +kernel

private theorem box12134_4_gram163_run : box12134_4_gram161_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893) = box12134_4_gram163_run0 :=
  box12134_4_gram163_run0_eq

def box12134_4_gram163 : Tree 12 := .close 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893
private theorem box12134_4_gram163_checked : box12134_4_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram161_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram163_run (by decide +kernel)

def box12134_4_gram161 : Tree 12 := .split 0 0x0 9 10 (88303735957384) box12134_4_gram162 box12134_4_gram163
private theorem box12134_4_gram161_checked : box12134_4_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram159_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram161_run box12134_4_gram161_left_eq box12134_4_gram161_right_eq box12134_4_gram162_checked box12134_4_gram163_checked

def box12134_4_gram159 : Tree 12 := .split 2 0x81939183 3 10 (-88303735957386) box12134_4_gram160 box12134_4_gram161
private theorem box12134_4_gram159_checked : box12134_4_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram158_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram159_run box12134_4_gram159_left_eq box12134_4_gram159_right_eq box12134_4_gram160_checked box12134_4_gram161_checked

private def box12134_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram158_right.bind (run row12134Orientation.signs 25 0x30a770a3a0937093a07390a1a0917091a1979174a093978387919031a194917490a39783a073708197418731819397839183))).map Grid.toRows)
private def box12134_4_gram164_run0 : Option (Grid 12) := box12134_4_gram164_run0Rows.map Grid.ofRows
private theorem box12134_4_gram164_run0_eq : (box12134_4_gram158_right.bind (run row12134Orientation.signs 25 0x30a770a3a0937093a07390a1a0917091a1979174a093978387919031a194917490a39783a073708197418731819397839183)) = box12134_4_gram164_run0 := by decide +kernel

private theorem box12134_4_gram164_run : box12134_4_gram158_right.bind (run row12134Orientation.signs 25 0x30a770a3a0937093a07390a1a0917091a1979174a093978387919031a194917490a39783a073708197418731819397839183) = box12134_4_gram164_run0 :=
  box12134_4_gram164_run0_eq

def box12134_4_gram164 : Tree 12 := .close 25 0x30a770a3a0937093a07390a1a0917091a1979174a093978387919031a194917490a39783a073708197418731819397839183
private theorem box12134_4_gram164_checked : box12134_4_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram158_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram164_run (by decide +kernel)

def box12134_4_gram158 : Tree 12 := .split 0 0x0 3 9 (182168797330018) box12134_4_gram159 box12134_4_gram164
private theorem box12134_4_gram158_checked : box12134_4_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram158_run box12134_4_gram158_left_eq box12134_4_gram158_right_eq box12134_4_gram159_checked box12134_4_gram164_checked

def box12134_4_gram152 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram153 box12134_4_gram158
private theorem box12134_4_gram152_checked : box12134_4_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram151_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram152_run box12134_4_gram152_left_eq box12134_4_gram152_right_eq box12134_4_gram153_checked box12134_4_gram158_checked

private theorem box12134_4_gram165_run : box12134_4_gram151_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram151_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram151_right

private def box12134_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram151_right 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram165_left : Option (Grid 12) := box12134_4_gram165_leftRows.map Grid.ofRows
private theorem box12134_4_gram165_left_eq : splitChild? row12134Orientation.signs box12134_4_gram151_right 0 0 9 10 (64837470614226) false = box12134_4_gram165_left := by decide +kernel

private def box12134_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram151_right 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram165_right : Option (Grid 12) := box12134_4_gram165_rightRows.map Grid.ofRows
private theorem box12134_4_gram165_right_eq : splitChild? row12134Orientation.signs box12134_4_gram151_right 0 0 9 10 (64837470614226) true = box12134_4_gram165_right := by decide +kernel

private def box12134_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram165_left.bind (run row12134Orientation.signs 9 0xa9b4b4a9a9b4b4a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_4_gram166_run0 : Option (Grid 12) := box12134_4_gram166_run0Rows.map Grid.ofRows
private theorem box12134_4_gram166_run0_eq : (box12134_4_gram165_left.bind (run row12134Orientation.signs 9 0xa9b4b4a9a9b4b4a9a9b4b4a997a487a3a893)) = box12134_4_gram166_run0 := by decide +kernel

private theorem box12134_4_gram166_run : box12134_4_gram165_left.bind (run row12134Orientation.signs 9 0xa9b4b4a9a9b4b4a9a9b4b4a997a487a3a893) = box12134_4_gram166_run0 :=
  box12134_4_gram166_run0_eq

private def box12134_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram166_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram166_left : Option (Grid 12) := box12134_4_gram166_leftRows.map Grid.ofRows
private theorem box12134_4_gram166_left_eq : splitChild? row12134Orientation.signs box12134_4_gram166_run0 0 0 3 9 (182168797330018) false = box12134_4_gram166_left := by decide +kernel

private def box12134_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram166_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram166_right : Option (Grid 12) := box12134_4_gram166_rightRows.map Grid.ofRows
private theorem box12134_4_gram166_right_eq : splitChild? row12134Orientation.signs box12134_4_gram166_run0 0 0 3 9 (182168797330018) true = box12134_4_gram166_right := by decide +kernel

private def box12134_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram166_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783))).map Grid.toRows)
private def box12134_4_gram167_run0 : Option (Grid 12) := box12134_4_gram167_run0Rows.map Grid.ofRows
private theorem box12134_4_gram167_run0_eq : (box12134_4_gram166_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783)) = box12134_4_gram167_run0 := by decide +kernel

private theorem box12134_4_gram167_run : box12134_4_gram166_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783) = box12134_4_gram167_run0 :=
  box12134_4_gram167_run0_eq

def box12134_4_gram167 : Tree 12 := .close 5 0x304143a9439191749783
private theorem box12134_4_gram167_checked : box12134_4_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram166_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram167_run (by decide +kernel)

private def box12134_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram166_right.bind (run row12134Orientation.signs 11 0xa197a194978397a191a7a194917487a3a89397839183))).map Grid.toRows)
private def box12134_4_gram168_run0 : Option (Grid 12) := box12134_4_gram168_run0Rows.map Grid.ofRows
private theorem box12134_4_gram168_run0_eq : (box12134_4_gram166_right.bind (run row12134Orientation.signs 11 0xa197a194978397a191a7a194917487a3a89397839183)) = box12134_4_gram168_run0 := by decide +kernel

private theorem box12134_4_gram168_run : box12134_4_gram166_right.bind (run row12134Orientation.signs 11 0xa197a194978397a191a7a194917487a3a89397839183) = box12134_4_gram168_run0 :=
  box12134_4_gram168_run0_eq

def box12134_4_gram168 : Tree 12 := .close 11 0xa197a194978397a191a7a194917487a3a89397839183
private theorem box12134_4_gram168_checked : box12134_4_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram168_run (by decide +kernel)

def box12134_4_gram166 : Tree 12 := .split 9 0xa9b4b4a9a9b4b4a9a9b4b4a997a487a3a893 3 9 (182168797330018) box12134_4_gram167 box12134_4_gram168
private theorem box12134_4_gram166_checked : box12134_4_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram165_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram166_run box12134_4_gram166_left_eq box12134_4_gram166_right_eq box12134_4_gram167_checked box12134_4_gram168_checked

private def box12134_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram165_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram169_run0 : Option (Grid 12) := box12134_4_gram169_run0Rows.map Grid.ofRows
private theorem box12134_4_gram169_run0_eq : (box12134_4_gram165_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram169_run0 := by decide +kernel

private theorem box12134_4_gram169_run : box12134_4_gram165_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram169_run0 :=
  box12134_4_gram169_run0_eq

private def box12134_4_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram169_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram169_left : Option (Grid 12) := box12134_4_gram169_leftRows.map Grid.ofRows
private theorem box12134_4_gram169_left_eq : splitChild? row12134Orientation.signs box12134_4_gram169_run0 0 0 3 9 (182168797330018) false = box12134_4_gram169_left := by decide +kernel

private def box12134_4_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram169_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram169_right : Option (Grid 12) := box12134_4_gram169_rightRows.map Grid.ofRows
private theorem box12134_4_gram169_right_eq : splitChild? row12134Orientation.signs box12134_4_gram169_run0 0 0 3 9 (182168797330018) true = box12134_4_gram169_right := by decide +kernel

private def box12134_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram169_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183))).map Grid.toRows)
private def box12134_4_gram170_run0 : Option (Grid 12) := box12134_4_gram170_run0Rows.map Grid.ofRows
private theorem box12134_4_gram170_run0_eq : (box12134_4_gram169_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183)) = box12134_4_gram170_run0 := by decide +kernel

private theorem box12134_4_gram170_run : box12134_4_gram169_left.bind (run row12134Orientation.signs 5 0x978387a3a89381939183) = box12134_4_gram170_run0 :=
  box12134_4_gram170_run0_eq

private def box12134_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram170_run0 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram170_left : Option (Grid 12) := box12134_4_gram170_leftRows.map Grid.ofRows
private theorem box12134_4_gram170_left_eq : splitChild? row12134Orientation.signs box12134_4_gram170_run0 0 0 3 10 (-41371205271069) false = box12134_4_gram170_left := by decide +kernel

private def box12134_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram170_run0 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram170_right : Option (Grid 12) := box12134_4_gram170_rightRows.map Grid.ofRows
private theorem box12134_4_gram170_right_eq : splitChild? row12134Orientation.signs box12134_4_gram170_run0 0 0 3 10 (-41371205271069) true = box12134_4_gram170_right := by decide +kernel

private def box12134_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram170_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_4_gram171_run0 : Option (Grid 12) := box12134_4_gram171_run0Rows.map Grid.ofRows
private theorem box12134_4_gram171_run0_eq : (box12134_4_gram170_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_4_gram171_run0 := by decide +kernel

private theorem box12134_4_gram171_run : box12134_4_gram170_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_4_gram171_run0 :=
  box12134_4_gram171_run0_eq

private def box12134_4_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram171_run0 0 0 9 10 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram171_left : Option (Grid 12) := box12134_4_gram171_leftRows.map Grid.ofRows
private theorem box12134_4_gram171_left_eq : splitChild? row12134Orientation.signs box12134_4_gram171_run0 0 0 9 10 (88303735957384) false = box12134_4_gram171_left := by decide +kernel

private def box12134_4_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram171_run0 0 0 9 10 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram171_right : Option (Grid 12) := box12134_4_gram171_rightRows.map Grid.ofRows
private theorem box12134_4_gram171_right_eq : splitChild? row12134Orientation.signs box12134_4_gram171_run0 0 0 9 10 (88303735957384) true = box12134_4_gram171_right := by decide +kernel

private def box12134_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram171_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_4_gram172_run0 : Option (Grid 12) := box12134_4_gram172_run0Rows.map Grid.ofRows
private theorem box12134_4_gram172_run0_eq : (box12134_4_gram171_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_4_gram172_run0 := by decide +kernel

private theorem box12134_4_gram172_run : box12134_4_gram171_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_4_gram172_run0 :=
  box12134_4_gram172_run0_eq

def box12134_4_gram172 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_4_gram172_checked : box12134_4_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram172_run (by decide +kernel)

private def box12134_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram171_right.bind (run row12134Orientation.signs 6 0x304143a943919174974197a3))).map Grid.toRows)
private def box12134_4_gram173_run0 : Option (Grid 12) := box12134_4_gram173_run0Rows.map Grid.ofRows
private theorem box12134_4_gram173_run0_eq : (box12134_4_gram171_right.bind (run row12134Orientation.signs 6 0x304143a943919174974197a3)) = box12134_4_gram173_run0 := by decide +kernel

private theorem box12134_4_gram173_run : box12134_4_gram171_right.bind (run row12134Orientation.signs 6 0x304143a943919174974197a3) = box12134_4_gram173_run0 :=
  box12134_4_gram173_run0_eq

def box12134_4_gram173 : Tree 12 := .close 6 0x304143a943919174974197a3
private theorem box12134_4_gram173_checked : box12134_4_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram173_run (by decide +kernel)

def box12134_4_gram171 : Tree 12 := .split 3 0x978387a3a893 9 10 (88303735957384) box12134_4_gram172 box12134_4_gram173
private theorem box12134_4_gram171_checked : box12134_4_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram171_run box12134_4_gram171_left_eq box12134_4_gram171_right_eq box12134_4_gram172_checked box12134_4_gram173_checked

private def box12134_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram170_right.bind (run row12134Orientation.signs 22 0x70434310709390414031431043a94391403143109174978343914081403184b9b8a943a7917497a387a3a893))).map Grid.toRows)
private def box12134_4_gram174_run0 : Option (Grid 12) := box12134_4_gram174_run0Rows.map Grid.ofRows
private theorem box12134_4_gram174_run0_eq : (box12134_4_gram170_right.bind (run row12134Orientation.signs 22 0x70434310709390414031431043a94391403143109174978343914081403184b9b8a943a7917497a387a3a893)) = box12134_4_gram174_run0 := by decide +kernel

private theorem box12134_4_gram174_run : box12134_4_gram170_right.bind (run row12134Orientation.signs 22 0x70434310709390414031431043a94391403143109174978343914081403184b9b8a943a7917497a387a3a893) = box12134_4_gram174_run0 :=
  box12134_4_gram174_run0_eq

def box12134_4_gram174 : Tree 12 := .close 22 0x70434310709390414031431043a94391403143109174978343914081403184b9b8a943a7917497a387a3a893
private theorem box12134_4_gram174_checked : box12134_4_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram174_run (by decide +kernel)

def box12134_4_gram170 : Tree 12 := .split 5 0x978387a3a89381939183 3 10 (-41371205271069) box12134_4_gram171 box12134_4_gram174
private theorem box12134_4_gram170_checked : box12134_4_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram169_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram170_run box12134_4_gram170_left_eq box12134_4_gram170_right_eq box12134_4_gram171_checked box12134_4_gram174_checked

private def box12134_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram169_right.bind (run row12134Orientation.signs 23 0x43904310904140314310439140314310917497838791439140314310917497839741873140314398819397839183))).map Grid.toRows)
private def box12134_4_gram175_run0 : Option (Grid 12) := box12134_4_gram175_run0Rows.map Grid.ofRows
private theorem box12134_4_gram175_run0_eq : (box12134_4_gram169_right.bind (run row12134Orientation.signs 23 0x43904310904140314310439140314310917497838791439140314310917497839741873140314398819397839183)) = box12134_4_gram175_run0 := by decide +kernel

private theorem box12134_4_gram175_run : box12134_4_gram169_right.bind (run row12134Orientation.signs 23 0x43904310904140314310439140314310917497838791439140314310917497839741873140314398819397839183) = box12134_4_gram175_run0 :=
  box12134_4_gram175_run0_eq

def box12134_4_gram175 : Tree 12 := .close 23 0x43904310904140314310439140314310917497838791439140314310917497839741873140314398819397839183
private theorem box12134_4_gram175_checked : box12134_4_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram169_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram175_run (by decide +kernel)

def box12134_4_gram169 : Tree 12 := .split 1 0xb4a9 3 9 (182168797330018) box12134_4_gram170 box12134_4_gram175
private theorem box12134_4_gram169_checked : box12134_4_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram165_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram169_run box12134_4_gram169_left_eq box12134_4_gram169_right_eq box12134_4_gram170_checked box12134_4_gram175_checked

def box12134_4_gram165 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram166 box12134_4_gram169
private theorem box12134_4_gram165_checked : box12134_4_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram165_run box12134_4_gram165_left_eq box12134_4_gram165_right_eq box12134_4_gram166_checked box12134_4_gram169_checked

def box12134_4_gram151 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box12134_4_gram152 box12134_4_gram165
private theorem box12134_4_gram151_checked : box12134_4_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram151_run box12134_4_gram151_left_eq box12134_4_gram151_right_eq box12134_4_gram152_checked box12134_4_gram165_checked

def box12134_4_gram127 : Tree 12 := .split 1 0x97a4 3 9 (158702531986860) box12134_4_gram128 box12134_4_gram151
theorem box12134_4_gram127_checked : box12134_4_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram126_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram127_run box12134_4_gram127_left_eq box12134_4_gram127_right_eq box12134_4_gram128_checked box12134_4_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
