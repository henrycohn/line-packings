module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram132_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_6_gram133_run0 : Option (Grid 12) := box12134_6_gram133_run0Rows.map Grid.ofRows
private theorem box12134_6_gram133_run0_eq : (box12134_6_gram132_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_6_gram133_run0 := by decide +kernel

private theorem box12134_6_gram133_run : box12134_6_gram132_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_6_gram133_run0 :=
  box12134_6_gram133_run0_eq

private def box12134_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_run0 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram133_left : Option (Grid 12) := box12134_6_gram133_leftRows.map Grid.ofRows
private theorem box12134_6_gram133_left_eq : splitChild? row12134Orientation.signs box12134_6_gram133_run0 0 0 3 9 (159796477886776) false = box12134_6_gram133_left := by decide +kernel

private def box12134_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_run0 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram133_right : Option (Grid 12) := box12134_6_gram133_rightRows.map Grid.ofRows
private theorem box12134_6_gram133_right_eq : splitChild? row12134Orientation.signs box12134_6_gram133_run0 0 0 3 9 (159796477886776) true = box12134_6_gram133_right := by decide +kernel

private theorem box12134_6_gram134_run : box12134_6_gram133_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram133_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram133_left

private def box12134_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_left 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram134_left : Option (Grid 12) := box12134_6_gram134_leftRows.map Grid.ofRows
private theorem box12134_6_gram134_left_eq : splitChild? row12134Orientation.signs box12134_6_gram133_left 0 0 3 10 (-66641564686245) false = box12134_6_gram134_left := by decide +kernel

private def box12134_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_left 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram134_right : Option (Grid 12) := box12134_6_gram134_rightRows.map Grid.ofRows
private theorem box12134_6_gram134_right_eq : splitChild? row12134Orientation.signs box12134_6_gram133_left 0 0 3 10 (-66641564686245) true = box12134_6_gram134_right := by decide +kernel

private theorem box12134_6_gram135_run : box12134_6_gram134_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram134_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram134_left

private def box12134_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram134_left 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram135_left : Option (Grid 12) := box12134_6_gram135_leftRows.map Grid.ofRows
private theorem box12134_6_gram135_left_eq : splitChild? row12134Orientation.signs box12134_6_gram134_left 0 0 9 10 (66641564686244) false = box12134_6_gram135_left := by decide +kernel

private def box12134_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram134_left 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram135_right : Option (Grid 12) := box12134_6_gram135_rightRows.map Grid.ofRows
private theorem box12134_6_gram135_right_eq : splitChild? row12134Orientation.signs box12134_6_gram134_left 0 0 9 10 (66641564686244) true = box12134_6_gram135_right := by decide +kernel

private def box12134_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram135_left.bind (run row12134Orientation.signs 32 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_6_gram136_run0 : Option (Grid 12) := box12134_6_gram136_run0Rows.map Grid.ofRows
private theorem box12134_6_gram136_run0_eq : (box12134_6_gram135_left.bind (run row12134Orientation.signs 32 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4)) = box12134_6_gram136_run0 := by decide +kernel

private def box12134_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram136_run0.bind (run row12134Orientation.signs 32 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4))).map Grid.toRows)
private def box12134_6_gram136_run32 : Option (Grid 12) := box12134_6_gram136_run32Rows.map Grid.ofRows
private theorem box12134_6_gram136_run32_eq : (box12134_6_gram136_run0.bind (run row12134Orientation.signs 32 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4)) = box12134_6_gram136_run32 := by decide +kernel

private def box12134_6_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram136_run32.bind (run row12134Orientation.signs 18 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b384939783403187404310))).map Grid.toRows)
private def box12134_6_gram136_run64 : Option (Grid 12) := box12134_6_gram136_run64Rows.map Grid.ofRows
private theorem box12134_6_gram136_run64_eq : (box12134_6_gram136_run32.bind (run row12134Orientation.signs 18 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b384939783403187404310)) = box12134_6_gram136_run64 := by decide +kernel

private theorem box12134_6_gram136_run : box12134_6_gram135_left.bind (run row12134Orientation.signs 82 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4) = box12134_6_gram136_run64 :=
  run_from_eq row12134Orientation.signs 32 50 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4 box12134_6_gram136_run0_eq (run_from_eq row12134Orientation.signs 32 18 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4 box12134_6_gram136_run32_eq (box12134_6_gram136_run64_eq))

private def box12134_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram136_run64 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram136_left : Option (Grid 12) := box12134_6_gram136_leftRows.map Grid.ofRows
private theorem box12134_6_gram136_left_eq : splitChild? row12134Orientation.signs box12134_6_gram136_run64 0 0 3 9 (136507749586643) false = box12134_6_gram136_left := by decide +kernel

private def box12134_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram136_run64 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram136_right : Option (Grid 12) := box12134_6_gram136_rightRows.map Grid.ofRows
private theorem box12134_6_gram136_right_eq : splitChild? row12134Orientation.signs box12134_6_gram136_run64 0 0 3 9 (136507749586643) true = box12134_6_gram136_right := by decide +kernel

private def box12134_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram136_left.bind (run row12134Orientation.signs 3 0xa39797a39783))).map Grid.toRows)
private def box12134_6_gram137_run0 : Option (Grid 12) := box12134_6_gram137_run0Rows.map Grid.ofRows
private theorem box12134_6_gram137_run0_eq : (box12134_6_gram136_left.bind (run row12134Orientation.signs 3 0xa39797a39783)) = box12134_6_gram137_run0 := by decide +kernel

private theorem box12134_6_gram137_run : box12134_6_gram136_left.bind (run row12134Orientation.signs 3 0xa39797a39783) = box12134_6_gram137_run0 :=
  box12134_6_gram137_run0_eq

def box12134_6_gram137 : Tree 12 := .close 3 0xa39797a39783
private theorem box12134_6_gram137_checked : box12134_6_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram136_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram137_run (by decide +kernel)

private def box12134_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram136_right.bind (run row12134Orientation.signs 16 0x30a7a09490a370a3a0937093a0419041403143a9a397a197917497a397838791))).map Grid.toRows)
private def box12134_6_gram138_run0 : Option (Grid 12) := box12134_6_gram138_run0Rows.map Grid.ofRows
private theorem box12134_6_gram138_run0_eq : (box12134_6_gram136_right.bind (run row12134Orientation.signs 16 0x30a7a09490a370a3a0937093a0419041403143a9a397a197917497a397838791)) = box12134_6_gram138_run0 := by decide +kernel

private theorem box12134_6_gram138_run : box12134_6_gram136_right.bind (run row12134Orientation.signs 16 0x30a7a09490a370a3a0937093a0419041403143a9a397a197917497a397838791) = box12134_6_gram138_run0 :=
  box12134_6_gram138_run0_eq

def box12134_6_gram138 : Tree 12 := .close 16 0x30a7a09490a370a3a0937093a0419041403143a9a397a197917497a397838791
private theorem box12134_6_gram138_checked : box12134_6_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram136_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram138_run (by decide +kernel)

def box12134_6_gram136 : Tree 12 := .split 82 0x91a49174a1b3819397838740b3a7b1a491a4b794a1949174a1b38493978340318740431043a9b3a7a9b4b1a4b794a1949174a1b3849397837081403187404310b4a943a9b3a7a9b4b1a4b794a1b3849381939783403187404310b4a9b3a943a9b3a7a9b4b1a4b794a194917484939783403187404310b4a943a9a9b4849340314310b4a943a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4 3 9 (136507749586643) box12134_6_gram137 box12134_6_gram138
private theorem box12134_6_gram136_checked : box12134_6_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram136_run box12134_6_gram136_left_eq box12134_6_gram136_right_eq box12134_6_gram137_checked box12134_6_gram138_checked

private def box12134_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram135_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram139_run0 : Option (Grid 12) := box12134_6_gram139_run0Rows.map Grid.ofRows
private theorem box12134_6_gram139_run0_eq : (box12134_6_gram135_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram139_run0 := by decide +kernel

private theorem box12134_6_gram139_run : box12134_6_gram135_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram139_run0 :=
  box12134_6_gram139_run0_eq

private def box12134_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram139_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram139_left : Option (Grid 12) := box12134_6_gram139_leftRows.map Grid.ofRows
private theorem box12134_6_gram139_left_eq : splitChild? row12134Orientation.signs box12134_6_gram139_run0 0 0 3 9 (136507749586643) false = box12134_6_gram139_left := by decide +kernel

private def box12134_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram139_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram139_right : Option (Grid 12) := box12134_6_gram139_rightRows.map Grid.ofRows
private theorem box12134_6_gram139_right_eq : splitChild? row12134Orientation.signs box12134_6_gram139_run0 0 0 3 9 (136507749586643) true = box12134_6_gram139_right := by decide +kernel

private theorem box12134_6_gram140_run : box12134_6_gram139_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram139_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram139_left

private def box12134_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram139_left 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram140_left : Option (Grid 12) := box12134_6_gram140_leftRows.map Grid.ofRows
private theorem box12134_6_gram140_left_eq : splitChild? row12134Orientation.signs box12134_6_gram139_left 0 0 3 10 (-89930292986378) false = box12134_6_gram140_left := by decide +kernel

private def box12134_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram139_left 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram140_right : Option (Grid 12) := box12134_6_gram140_rightRows.map Grid.ofRows
private theorem box12134_6_gram140_right_eq : splitChild? row12134Orientation.signs box12134_6_gram139_left 0 0 3 10 (-89930292986378) true = box12134_6_gram140_right := by decide +kernel

private def box12134_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram140_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_6_gram141_run0 : Option (Grid 12) := box12134_6_gram141_run0Rows.map Grid.ofRows
private theorem box12134_6_gram141_run0_eq : (box12134_6_gram140_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_6_gram141_run0 := by decide +kernel

private theorem box12134_6_gram141_run : box12134_6_gram140_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_6_gram141_run0 :=
  box12134_6_gram141_run0_eq

private def box12134_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram141_run0 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram141_left : Option (Grid 12) := box12134_6_gram141_leftRows.map Grid.ofRows
private theorem box12134_6_gram141_left_eq : splitChild? row12134Orientation.signs box12134_6_gram141_run0 0 0 9 10 (89930292986377) false = box12134_6_gram141_left := by decide +kernel

private def box12134_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram141_run0 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram141_right : Option (Grid 12) := box12134_6_gram141_rightRows.map Grid.ofRows
private theorem box12134_6_gram141_right_eq : splitChild? row12134Orientation.signs box12134_6_gram141_run0 0 0 9 10 (89930292986377) true = box12134_6_gram141_right := by decide +kernel

private def box12134_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram141_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3))).map Grid.toRows)
private def box12134_6_gram142_run0 : Option (Grid 12) := box12134_6_gram142_run0Rows.map Grid.ofRows
private theorem box12134_6_gram142_run0_eq : (box12134_6_gram141_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3)) = box12134_6_gram142_run0 := by decide +kernel

private theorem box12134_6_gram142_run : box12134_6_gram141_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3) = box12134_6_gram142_run0 :=
  box12134_6_gram142_run0_eq

def box12134_6_gram142 : Tree 12 := .close 6 0x304143b9b4a9b3a7b79497a3
private theorem box12134_6_gram142_checked : box12134_6_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram141_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram142_run (by decide +kernel)

private def box12134_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram141_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_6_gram143_run0 : Option (Grid 12) := box12134_6_gram143_run0Rows.map Grid.ofRows
private theorem box12134_6_gram143_run0_eq : (box12134_6_gram141_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_6_gram143_run0 := by decide +kernel

private theorem box12134_6_gram143_run : box12134_6_gram141_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_6_gram143_run0 :=
  box12134_6_gram143_run0_eq

def box12134_6_gram143 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_6_gram143_checked : box12134_6_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram141_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram143_run (by decide +kernel)

def box12134_6_gram141 : Tree 12 := .split 3 0x978387a3a893 9 10 (89930292986377) box12134_6_gram142 box12134_6_gram143
private theorem box12134_6_gram141_checked : box12134_6_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram141_run box12134_6_gram141_left_eq box12134_6_gram141_right_eq box12134_6_gram142_checked box12134_6_gram143_checked

private def box12134_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram140_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_6_gram144_run0 : Option (Grid 12) := box12134_6_gram144_run0Rows.map Grid.ofRows
private theorem box12134_6_gram144_run0_eq : (box12134_6_gram140_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893)) = box12134_6_gram144_run0 := by decide +kernel

private theorem box12134_6_gram144_run : box12134_6_gram140_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893) = box12134_6_gram144_run0 :=
  box12134_6_gram144_run0_eq

private def box12134_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram144_run0 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram144_left : Option (Grid 12) := box12134_6_gram144_leftRows.map Grid.ofRows
private theorem box12134_6_gram144_left_eq : splitChild? row12134Orientation.signs box12134_6_gram144_run0 0 0 9 10 (89930292986377) false = box12134_6_gram144_left := by decide +kernel

private def box12134_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram144_run0 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram144_right : Option (Grid 12) := box12134_6_gram144_rightRows.map Grid.ofRows
private theorem box12134_6_gram144_right_eq : splitChild? row12134Orientation.signs box12134_6_gram144_run0 0 0 9 10 (89930292986377) true = box12134_6_gram144_right := by decide +kernel

private def box12134_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram144_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b39497a34310))).map Grid.toRows)
private def box12134_6_gram145_run0 : Option (Grid 12) := box12134_6_gram145_run0Rows.map Grid.ofRows
private theorem box12134_6_gram145_run0_eq : (box12134_6_gram144_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b39497a34310)) = box12134_6_gram145_run0 := by decide +kernel

private theorem box12134_6_gram145_run : box12134_6_gram144_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7b794b39497a34310) = box12134_6_gram145_run0 :=
  box12134_6_gram145_run0_eq

def box12134_6_gram145 : Tree 12 := .close 7 0xa3b9b3a9b3a7b794b39497a34310
private theorem box12134_6_gram145_checked : box12134_6_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram144_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram145_run (by decide +kernel)

private def box12134_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram144_right.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394))).map Grid.toRows)
private def box12134_6_gram146_run0 : Option (Grid 12) := box12134_6_gram146_run0Rows.map Grid.ofRows
private theorem box12134_6_gram146_run0_eq : (box12134_6_gram144_right.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394)) = box12134_6_gram146_run0 := by decide +kernel

private theorem box12134_6_gram146_run : box12134_6_gram144_right.bind (run row12134Orientation.signs 3 0xa3b9b3a9b394) = box12134_6_gram146_run0 :=
  box12134_6_gram146_run0_eq

def box12134_6_gram146 : Tree 12 := .close 3 0xa3b9b3a9b394
private theorem box12134_6_gram146_checked : box12134_6_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram144_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram146_run (by decide +kernel)

def box12134_6_gram144 : Tree 12 := .split 9 0x40314310b3a7b7949783403143a987a3a893 9 10 (89930292986377) box12134_6_gram145 box12134_6_gram146
private theorem box12134_6_gram144_checked : box12134_6_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram144_run box12134_6_gram144_left_eq box12134_6_gram144_right_eq box12134_6_gram145_checked box12134_6_gram146_checked

def box12134_6_gram140 : Tree 12 := .split 0 0x0 3 10 (-89930292986378) box12134_6_gram141 box12134_6_gram144
private theorem box12134_6_gram140_checked : box12134_6_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram140_run box12134_6_gram140_left_eq box12134_6_gram140_right_eq box12134_6_gram141_checked box12134_6_gram144_checked

private def box12134_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram139_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_6_gram147_run0 : Option (Grid 12) := box12134_6_gram147_run0Rows.map Grid.ofRows
private theorem box12134_6_gram147_run0_eq : (box12134_6_gram139_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_6_gram147_run0 := by decide +kernel

private theorem box12134_6_gram147_run : box12134_6_gram139_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_6_gram147_run0 :=
  box12134_6_gram147_run0_eq

private def box12134_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram147_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram147_left : Option (Grid 12) := box12134_6_gram147_leftRows.map Grid.ofRows
private theorem box12134_6_gram147_left_eq : splitChild? row12134Orientation.signs box12134_6_gram147_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram147_left := by decide +kernel

private def box12134_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram147_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram147_right : Option (Grid 12) := box12134_6_gram147_rightRows.map Grid.ofRows
private theorem box12134_6_gram147_right_eq : splitChild? row12134Orientation.signs box12134_6_gram147_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram147_right := by decide +kernel

private def box12134_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram147_left.bind (run row12134Orientation.signs 18 0xa09490a3a073a0434031431043987084849384719031403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_6_gram148_run0 : Option (Grid 12) := box12134_6_gram148_run0Rows.map Grid.ofRows
private theorem box12134_6_gram148_run0_eq : (box12134_6_gram147_left.bind (run row12134Orientation.signs 18 0xa09490a3a073a0434031431043987084849384719031403143988173847143a787a3a893)) = box12134_6_gram148_run0 := by decide +kernel

private theorem box12134_6_gram148_run : box12134_6_gram147_left.bind (run row12134Orientation.signs 18 0xa09490a3a073a0434031431043987084849384719031403143988173847143a787a3a893) = box12134_6_gram148_run0 :=
  box12134_6_gram148_run0_eq

def box12134_6_gram148 : Tree 12 := .close 18 0xa09490a3a073a0434031431043987084849384719031403143988173847143a787a3a893
private theorem box12134_6_gram148_checked : box12134_6_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram148_run (by decide +kernel)

private theorem box12134_6_gram149_run : box12134_6_gram147_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram147_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram147_right

private def box12134_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram147_right 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram149_left : Option (Grid 12) := box12134_6_gram149_leftRows.map Grid.ofRows
private theorem box12134_6_gram149_left_eq : splitChild? row12134Orientation.signs box12134_6_gram147_right 0 0 9 10 (89930292986377) false = box12134_6_gram149_left := by decide +kernel

private def box12134_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram147_right 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram149_right : Option (Grid 12) := box12134_6_gram149_rightRows.map Grid.ofRows
private theorem box12134_6_gram149_right_eq : splitChild? row12134Orientation.signs box12134_6_gram147_right 0 0 9 10 (89930292986377) true = box12134_6_gram149_right := by decide +kernel

private def box12134_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram149_left.bind (run row12134Orientation.signs 22 0xa093a07370919041973190314031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_6_gram150_run0 : Option (Grid 12) := box12134_6_gram150_run0Rows.map Grid.ofRows
private theorem box12134_6_gram150_run0_eq : (box12134_6_gram149_left.bind (run row12134Orientation.signs 22 0xa093a07370919041973190314031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a3a893)) = box12134_6_gram150_run0 := by decide +kernel

private theorem box12134_6_gram150_run : box12134_6_gram149_left.bind (run row12134Orientation.signs 22 0xa093a07370919041973190314031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a3a893) = box12134_6_gram150_run0 :=
  box12134_6_gram150_run0_eq

def box12134_6_gram150 : Tree 12 := .close 22 0xa093a07370919041973190314031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a3a893
private theorem box12134_6_gram150_checked : box12134_6_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram149_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram150_run (by decide +kernel)

private def box12134_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram149_right.bind (run row12134Orientation.signs 17 0xa09490a3a0934031431043bab3a9b3a790a4b394a07370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_6_gram151_run0 : Option (Grid 12) := box12134_6_gram151_run0Rows.map Grid.ofRows
private theorem box12134_6_gram151_run0_eq : (box12134_6_gram149_right.bind (run row12134Orientation.signs 17 0xa09490a3a0934031431043bab3a9b3a790a4b394a07370814031b4a943a987a3a893)) = box12134_6_gram151_run0 := by decide +kernel

private theorem box12134_6_gram151_run : box12134_6_gram149_right.bind (run row12134Orientation.signs 17 0xa09490a3a0934031431043bab3a9b3a790a4b394a07370814031b4a943a987a3a893) = box12134_6_gram151_run0 :=
  box12134_6_gram151_run0_eq

def box12134_6_gram151 : Tree 12 := .close 17 0xa09490a3a0934031431043bab3a9b3a790a4b394a07370814031b4a943a987a3a893
private theorem box12134_6_gram151_checked : box12134_6_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram149_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram151_run (by decide +kernel)

def box12134_6_gram149 : Tree 12 := .split 0 0x0 9 10 (89930292986377) box12134_6_gram150 box12134_6_gram151
private theorem box12134_6_gram149_checked : box12134_6_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram147_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram149_run box12134_6_gram149_left_eq box12134_6_gram149_right_eq box12134_6_gram150_checked box12134_6_gram151_checked

def box12134_6_gram147 : Tree 12 := .split 1 0x8193 3 10 (-89930292986378) box12134_6_gram148 box12134_6_gram149
private theorem box12134_6_gram147_checked : box12134_6_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram139_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram147_run box12134_6_gram147_left_eq box12134_6_gram147_right_eq box12134_6_gram148_checked box12134_6_gram149_checked

def box12134_6_gram139 : Tree 12 := .split 1 0xb4a9 3 9 (136507749586643) box12134_6_gram140 box12134_6_gram147
private theorem box12134_6_gram139_checked : box12134_6_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram139_run box12134_6_gram139_left_eq box12134_6_gram139_right_eq box12134_6_gram140_checked box12134_6_gram147_checked

def box12134_6_gram135 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram136 box12134_6_gram139
private theorem box12134_6_gram135_checked : box12134_6_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram135_run box12134_6_gram135_left_eq box12134_6_gram135_right_eq box12134_6_gram136_checked box12134_6_gram139_checked

private theorem box12134_6_gram152_run : box12134_6_gram134_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram134_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram134_right

private def box12134_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram134_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram152_left : Option (Grid 12) := box12134_6_gram152_leftRows.map Grid.ofRows
private theorem box12134_6_gram152_left_eq : splitChild? row12134Orientation.signs box12134_6_gram134_right 0 0 9 10 (66641564686244) false = box12134_6_gram152_left := by decide +kernel

private def box12134_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram134_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram152_right : Option (Grid 12) := box12134_6_gram152_rightRows.map Grid.ofRows
private theorem box12134_6_gram152_right_eq : splitChild? row12134Orientation.signs box12134_6_gram134_right 0 0 9 10 (66641564686244) true = box12134_6_gram152_right := by decide +kernel

private def box12134_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram152_left.bind (run row12134Orientation.signs 30 0x304143bab3a7b3a4a3944310a9b4b794b39440314310b4a943a9a9b44081403184b9b8a9b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_6_gram153_run0 : Option (Grid 12) := box12134_6_gram153_run0Rows.map Grid.ofRows
private theorem box12134_6_gram153_run0_eq : (box12134_6_gram152_left.bind (run row12134Orientation.signs 30 0x304143bab3a7b3a4a3944310a9b4b794b39440314310b4a943a9a9b44081403184b9b8a9b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893)) = box12134_6_gram153_run0 := by decide +kernel

private theorem box12134_6_gram153_run : box12134_6_gram152_left.bind (run row12134Orientation.signs 30 0x304143bab3a7b3a4a3944310a9b4b794b39440314310b4a943a9a9b44081403184b9b8a9b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893) = box12134_6_gram153_run0 :=
  box12134_6_gram153_run0_eq

def box12134_6_gram153 : Tree 12 := .close 30 0x304143bab3a7b3a4a3944310a9b4b794b39440314310b4a943a9a9b44081403184b9b8a9b4a9a9b481934391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_6_gram153_checked : box12134_6_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram152_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram153_run (by decide +kernel)

private def box12134_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram152_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram154_run0 : Option (Grid 12) := box12134_6_gram154_run0Rows.map Grid.ofRows
private theorem box12134_6_gram154_run0_eq : (box12134_6_gram152_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram154_run0 := by decide +kernel

private theorem box12134_6_gram154_run : box12134_6_gram152_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram154_run0 :=
  box12134_6_gram154_run0_eq

private def box12134_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram154_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram154_left : Option (Grid 12) := box12134_6_gram154_leftRows.map Grid.ofRows
private theorem box12134_6_gram154_left_eq : splitChild? row12134Orientation.signs box12134_6_gram154_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram154_left := by decide +kernel

private def box12134_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram154_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram154_right : Option (Grid 12) := box12134_6_gram154_rightRows.map Grid.ofRows
private theorem box12134_6_gram154_right_eq : splitChild? row12134Orientation.signs box12134_6_gram154_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram154_right := by decide +kernel

private theorem box12134_6_gram155_run : box12134_6_gram154_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram154_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram154_left

private def box12134_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram154_left 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram155_left : Option (Grid 12) := box12134_6_gram155_leftRows.map Grid.ofRows
private theorem box12134_6_gram155_left_eq : splitChild? row12134Orientation.signs box12134_6_gram154_left 0 0 3 9 (136507749586643) false = box12134_6_gram155_left := by decide +kernel

private def box12134_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram154_left 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram155_right : Option (Grid 12) := box12134_6_gram155_rightRows.map Grid.ofRows
private theorem box12134_6_gram155_right_eq : splitChild? row12134Orientation.signs box12134_6_gram154_left 0 0 3 9 (136507749586643) true = box12134_6_gram155_right := by decide +kernel

private def box12134_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram155_left.bind (run row12134Orientation.signs 16 0x304143bab394431043bab3a9b39440314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_6_gram156_run0 : Option (Grid 12) := box12134_6_gram156_run0Rows.map Grid.ofRows
private theorem box12134_6_gram156_run0_eq : (box12134_6_gram155_left.bind (run row12134Orientation.signs 16 0x304143bab394431043bab3a9b39440314310b3a7b7949783403143a987a3a893)) = box12134_6_gram156_run0 := by decide +kernel

private theorem box12134_6_gram156_run : box12134_6_gram155_left.bind (run row12134Orientation.signs 16 0x304143bab394431043bab3a9b39440314310b3a7b7949783403143a987a3a893) = box12134_6_gram156_run0 :=
  box12134_6_gram156_run0_eq

def box12134_6_gram156 : Tree 12 := .close 16 0x304143bab394431043bab3a9b39440314310b3a7b7949783403143a987a3a893
private theorem box12134_6_gram156_checked : box12134_6_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram155_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram156_run (by decide +kernel)

private def box12134_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram155_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_6_gram157_run0 : Option (Grid 12) := box12134_6_gram157_run0Rows.map Grid.ofRows
private theorem box12134_6_gram157_run0_eq : (box12134_6_gram155_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_6_gram157_run0 := by decide +kernel

private theorem box12134_6_gram157_run : box12134_6_gram155_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_6_gram157_run0 :=
  box12134_6_gram157_run0_eq

private def box12134_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram157_run0 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram157_left : Option (Grid 12) := box12134_6_gram157_leftRows.map Grid.ofRows
private theorem box12134_6_gram157_left_eq : splitChild? row12134Orientation.signs box12134_6_gram157_run0 0 0 9 10 (89930292986377) false = box12134_6_gram157_left := by decide +kernel

private def box12134_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram157_run0 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram157_right : Option (Grid 12) := box12134_6_gram157_rightRows.map Grid.ofRows
private theorem box12134_6_gram157_right_eq : splitChild? row12134Orientation.signs box12134_6_gram157_run0 0 0 9 10 (89930292986377) true = box12134_6_gram157_right := by decide +kernel

private def box12134_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram157_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3))).map Grid.toRows)
private def box12134_6_gram158_run0 : Option (Grid 12) := box12134_6_gram158_run0Rows.map Grid.ofRows
private theorem box12134_6_gram158_run0_eq : (box12134_6_gram157_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3)) = box12134_6_gram158_run0 := by decide +kernel

private theorem box12134_6_gram158_run : box12134_6_gram157_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3) = box12134_6_gram158_run0 :=
  box12134_6_gram158_run0_eq

def box12134_6_gram158 : Tree 12 := .close 9 0x304143bab3a9b394b4a943a9b3a7b79497a3
private theorem box12134_6_gram158_checked : box12134_6_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram157_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram158_run (by decide +kernel)

private def box12134_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram157_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9))).map Grid.toRows)
private def box12134_6_gram159_run0 : Option (Grid 12) := box12134_6_gram159_run0Rows.map Grid.ofRows
private theorem box12134_6_gram159_run0_eq : (box12134_6_gram157_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9)) = box12134_6_gram159_run0 := by decide +kernel

private theorem box12134_6_gram159_run : box12134_6_gram157_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9) = box12134_6_gram159_run0 :=
  box12134_6_gram159_run0_eq

def box12134_6_gram159 : Tree 12 := .close 7 0x304143bab3a9b3a7b394b4a943a9
private theorem box12134_6_gram159_checked : box12134_6_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram157_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram159_run (by decide +kernel)

def box12134_6_gram157 : Tree 12 := .split 3 0x978387a3a893 9 10 (89930292986377) box12134_6_gram158 box12134_6_gram159
private theorem box12134_6_gram157_checked : box12134_6_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram155_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram157_run box12134_6_gram157_left_eq box12134_6_gram157_right_eq box12134_6_gram158_checked box12134_6_gram159_checked

def box12134_6_gram155 : Tree 12 := .split 0 0x0 3 9 (136507749586643) box12134_6_gram156 box12134_6_gram157
private theorem box12134_6_gram155_checked : box12134_6_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram154_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram155_run box12134_6_gram155_left_eq box12134_6_gram155_right_eq box12134_6_gram156_checked box12134_6_gram157_checked

private def box12134_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram154_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_6_gram160_run0 : Option (Grid 12) := box12134_6_gram160_run0Rows.map Grid.ofRows
private theorem box12134_6_gram160_run0_eq : (box12134_6_gram154_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_6_gram160_run0 := by decide +kernel

private theorem box12134_6_gram160_run : box12134_6_gram154_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_6_gram160_run0 :=
  box12134_6_gram160_run0_eq

private def box12134_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram160_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram160_left : Option (Grid 12) := box12134_6_gram160_leftRows.map Grid.ofRows
private theorem box12134_6_gram160_left_eq : splitChild? row12134Orientation.signs box12134_6_gram160_run0 0 0 3 9 (136507749586643) false = box12134_6_gram160_left := by decide +kernel

private def box12134_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram160_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram160_right : Option (Grid 12) := box12134_6_gram160_rightRows.map Grid.ofRows
private theorem box12134_6_gram160_right_eq : splitChild? row12134Orientation.signs box12134_6_gram160_run0 0 0 3 9 (136507749586643) true = box12134_6_gram160_right := by decide +kernel

private def box12134_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram160_left.bind (run row12134Orientation.signs 14 0xa094a0739073a04390437043904140314310403143109783403143a9))).map Grid.toRows)
private def box12134_6_gram161_run0 : Option (Grid 12) := box12134_6_gram161_run0Rows.map Grid.ofRows
private theorem box12134_6_gram161_run0_eq : (box12134_6_gram160_left.bind (run row12134Orientation.signs 14 0xa094a0739073a04390437043904140314310403143109783403143a9)) = box12134_6_gram161_run0 := by decide +kernel

private theorem box12134_6_gram161_run : box12134_6_gram160_left.bind (run row12134Orientation.signs 14 0xa094a0739073a04390437043904140314310403143109783403143a9) = box12134_6_gram161_run0 :=
  box12134_6_gram161_run0_eq

def box12134_6_gram161 : Tree 12 := .close 14 0xa094a0739073a04390437043904140314310403143109783403143a9
private theorem box12134_6_gram161_checked : box12134_6_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram160_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram161_run (by decide +kernel)

private def box12134_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram160_right.bind (run row12134Orientation.signs 10 0x93a4a394a9434310403143a94391917497a39783))).map Grid.toRows)
private def box12134_6_gram162_run0 : Option (Grid 12) := box12134_6_gram162_run0Rows.map Grid.ofRows
private theorem box12134_6_gram162_run0_eq : (box12134_6_gram160_right.bind (run row12134Orientation.signs 10 0x93a4a394a9434310403143a94391917497a39783)) = box12134_6_gram162_run0 := by decide +kernel

private theorem box12134_6_gram162_run : box12134_6_gram160_right.bind (run row12134Orientation.signs 10 0x93a4a394a9434310403143a94391917497a39783) = box12134_6_gram162_run0 :=
  box12134_6_gram162_run0_eq

def box12134_6_gram162 : Tree 12 := .close 10 0x93a4a394a9434310403143a94391917497a39783
private theorem box12134_6_gram162_checked : box12134_6_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram162_run (by decide +kernel)

def box12134_6_gram160 : Tree 12 := .split 1 0x87a3 3 9 (136507749586643) box12134_6_gram161 box12134_6_gram162
private theorem box12134_6_gram160_checked : box12134_6_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram160_run box12134_6_gram160_left_eq box12134_6_gram160_right_eq box12134_6_gram161_checked box12134_6_gram162_checked

def box12134_6_gram154 : Tree 12 := .split 1 0xb4a9 3 10 (-43352836386112) box12134_6_gram155 box12134_6_gram160
private theorem box12134_6_gram154_checked : box12134_6_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram152_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram154_run box12134_6_gram154_left_eq box12134_6_gram154_right_eq box12134_6_gram155_checked box12134_6_gram160_checked

def box12134_6_gram152 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram153 box12134_6_gram154
private theorem box12134_6_gram152_checked : box12134_6_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram152_run box12134_6_gram152_left_eq box12134_6_gram152_right_eq box12134_6_gram153_checked box12134_6_gram154_checked

def box12134_6_gram134 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box12134_6_gram135 box12134_6_gram152
private theorem box12134_6_gram134_checked : box12134_6_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram134_run box12134_6_gram134_left_eq box12134_6_gram134_right_eq box12134_6_gram135_checked box12134_6_gram152_checked

private theorem box12134_6_gram163_run : box12134_6_gram133_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram133_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram133_right

private def box12134_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_right 0 0 3 10 (-66641564686245) false).map Grid.toRows)
private def box12134_6_gram163_left : Option (Grid 12) := box12134_6_gram163_leftRows.map Grid.ofRows
private theorem box12134_6_gram163_left_eq : splitChild? row12134Orientation.signs box12134_6_gram133_right 0 0 3 10 (-66641564686245) false = box12134_6_gram163_left := by decide +kernel

private def box12134_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram133_right 0 0 3 10 (-66641564686245) true).map Grid.toRows)
private def box12134_6_gram163_right : Option (Grid 12) := box12134_6_gram163_rightRows.map Grid.ofRows
private theorem box12134_6_gram163_right_eq : splitChild? row12134Orientation.signs box12134_6_gram133_right 0 0 3 10 (-66641564686245) true = box12134_6_gram163_right := by decide +kernel

private theorem box12134_6_gram164_run : box12134_6_gram163_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram163_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram163_left

private def box12134_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram163_left 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram164_left : Option (Grid 12) := box12134_6_gram164_leftRows.map Grid.ofRows
private theorem box12134_6_gram164_left_eq : splitChild? row12134Orientation.signs box12134_6_gram163_left 0 0 9 10 (66641564686244) false = box12134_6_gram164_left := by decide +kernel

private def box12134_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram163_left 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram164_right : Option (Grid 12) := box12134_6_gram164_rightRows.map Grid.ofRows
private theorem box12134_6_gram164_right_eq : splitChild? row12134Orientation.signs box12134_6_gram163_left 0 0 9 10 (66641564686244) true = box12134_6_gram164_right := by decide +kernel

private def box12134_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram164_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9))).map Grid.toRows)
private def box12134_6_gram165_run0 : Option (Grid 12) := box12134_6_gram165_run0Rows.map Grid.ofRows
private theorem box12134_6_gram165_run0_eq : (box12134_6_gram164_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9)) = box12134_6_gram165_run0 := by decide +kernel

private theorem box12134_6_gram165_run : box12134_6_gram164_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9) = box12134_6_gram165_run0 :=
  box12134_6_gram165_run0_eq

private def box12134_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram165_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram165_left : Option (Grid 12) := box12134_6_gram165_leftRows.map Grid.ofRows
private theorem box12134_6_gram165_left_eq : splitChild? row12134Orientation.signs box12134_6_gram165_run0 0 0 3 9 (183085206186909) false = box12134_6_gram165_left := by decide +kernel

private def box12134_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram165_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram165_right : Option (Grid 12) := box12134_6_gram165_rightRows.map Grid.ofRows
private theorem box12134_6_gram165_right_eq : splitChild? row12134Orientation.signs box12134_6_gram165_run0 0 0 3 9 (183085206186909) true = box12134_6_gram165_right := by decide +kernel

private def box12134_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram165_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183))).map Grid.toRows)
private def box12134_6_gram166_run0 : Option (Grid 12) := box12134_6_gram166_run0Rows.map Grid.ofRows
private theorem box12134_6_gram166_run0_eq : (box12134_6_gram165_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183)) = box12134_6_gram166_run0 := by decide +kernel

private theorem box12134_6_gram166_run : box12134_6_gram165_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183) = box12134_6_gram166_run0 :=
  box12134_6_gram166_run0_eq

private def box12134_6_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram166_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram166_left : Option (Grid 12) := box12134_6_gram166_leftRows.map Grid.ofRows
private theorem box12134_6_gram166_left_eq : splitChild? row12134Orientation.signs box12134_6_gram166_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram166_left := by decide +kernel

private def box12134_6_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram166_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram166_right : Option (Grid 12) := box12134_6_gram166_rightRows.map Grid.ofRows
private theorem box12134_6_gram166_right_eq : splitChild? row12134Orientation.signs box12134_6_gram166_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram166_right := by decide +kernel

private def box12134_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram166_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_6_gram167_run0 : Option (Grid 12) := box12134_6_gram167_run0Rows.map Grid.ofRows
private theorem box12134_6_gram167_run0_eq : (box12134_6_gram166_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893)) = box12134_6_gram167_run0 := by decide +kernel

private theorem box12134_6_gram167_run : box12134_6_gram166_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893) = box12134_6_gram167_run0 :=
  box12134_6_gram167_run0_eq

def box12134_6_gram167 : Tree 12 := .close 10 0xa09490a3a073a04390437081403143a987a3a893
private theorem box12134_6_gram167_checked : box12134_6_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram166_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram167_run (by decide +kernel)

private def box12134_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram166_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893))).map Grid.toRows)
private def box12134_6_gram168_run0 : Option (Grid 12) := box12134_6_gram168_run0Rows.map Grid.ofRows
private theorem box12134_6_gram168_run0_eq : (box12134_6_gram166_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893)) = box12134_6_gram168_run0 := by decide +kernel

private theorem box12134_6_gram168_run : box12134_6_gram166_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893) = box12134_6_gram168_run0 :=
  box12134_6_gram168_run0_eq

def box12134_6_gram168 : Tree 12 := .close 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893
private theorem box12134_6_gram168_checked : box12134_6_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram168_run (by decide +kernel)

def box12134_6_gram166 : Tree 12 := .split 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183 3 10 (-89930292986378) box12134_6_gram167 box12134_6_gram168
private theorem box12134_6_gram166_checked : box12134_6_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram165_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram166_run box12134_6_gram166_left_eq box12134_6_gram166_right_eq box12134_6_gram167_checked box12134_6_gram168_checked

private def box12134_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram165_right.bind (run row12134Orientation.signs 18 0x91a7a197a1949174978397a18791a9b4a1949174978397418731b4a9a9b4819397839183))).map Grid.toRows)
private def box12134_6_gram169_run0 : Option (Grid 12) := box12134_6_gram169_run0Rows.map Grid.ofRows
private theorem box12134_6_gram169_run0_eq : (box12134_6_gram165_right.bind (run row12134Orientation.signs 18 0x91a7a197a1949174978397a18791a9b4a1949174978397418731b4a9a9b4819397839183)) = box12134_6_gram169_run0 := by decide +kernel

private theorem box12134_6_gram169_run : box12134_6_gram165_right.bind (run row12134Orientation.signs 18 0x91a7a197a1949174978397a18791a9b4a1949174978397418731b4a9a9b4819397839183) = box12134_6_gram169_run0 :=
  box12134_6_gram169_run0_eq

def box12134_6_gram169 : Tree 12 := .close 18 0x91a7a197a1949174978397a18791a9b4a1949174978397418731b4a9a9b4819397839183
private theorem box12134_6_gram169_checked : box12134_6_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram165_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram169_run (by decide +kernel)

def box12134_6_gram165 : Tree 12 := .split 3 0xb4a9a9b4b4a9 3 9 (183085206186909) box12134_6_gram166 box12134_6_gram169
private theorem box12134_6_gram165_checked : box12134_6_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram164_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram165_run box12134_6_gram165_left_eq box12134_6_gram165_right_eq box12134_6_gram166_checked box12134_6_gram169_checked

private def box12134_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram164_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_6_gram170_run0 : Option (Grid 12) := box12134_6_gram170_run0Rows.map Grid.ofRows
private theorem box12134_6_gram170_run0_eq : (box12134_6_gram164_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_6_gram170_run0 := by decide +kernel

private theorem box12134_6_gram170_run : box12134_6_gram164_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_6_gram170_run0 :=
  box12134_6_gram170_run0_eq

private def box12134_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram170_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram170_left : Option (Grid 12) := box12134_6_gram170_leftRows.map Grid.ofRows
private theorem box12134_6_gram170_left_eq : splitChild? row12134Orientation.signs box12134_6_gram170_run0 0 0 3 9 (183085206186909) false = box12134_6_gram170_left := by decide +kernel

private def box12134_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram170_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram170_right : Option (Grid 12) := box12134_6_gram170_rightRows.map Grid.ofRows
private theorem box12134_6_gram170_right_eq : splitChild? row12134Orientation.signs box12134_6_gram170_run0 0 0 3 9 (183085206186909) true = box12134_6_gram170_right := by decide +kernel

private def box12134_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183))).map Grid.toRows)
private def box12134_6_gram171_run0 : Option (Grid 12) := box12134_6_gram171_run0Rows.map Grid.ofRows
private theorem box12134_6_gram171_run0_eq : (box12134_6_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183)) = box12134_6_gram171_run0 := by decide +kernel

private theorem box12134_6_gram171_run : box12134_6_gram170_left.bind (run row12134Orientation.signs 3 0x873181939183) = box12134_6_gram171_run0 :=
  box12134_6_gram171_run0_eq

private def box12134_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram171_run0 0 0 3 10 (-89930292986378) false).map Grid.toRows)
private def box12134_6_gram171_left : Option (Grid 12) := box12134_6_gram171_leftRows.map Grid.ofRows
private theorem box12134_6_gram171_left_eq : splitChild? row12134Orientation.signs box12134_6_gram171_run0 0 0 3 10 (-89930292986378) false = box12134_6_gram171_left := by decide +kernel

private def box12134_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram171_run0 0 0 3 10 (-89930292986378) true).map Grid.toRows)
private def box12134_6_gram171_right : Option (Grid 12) := box12134_6_gram171_rightRows.map Grid.ofRows
private theorem box12134_6_gram171_right_eq : splitChild? row12134Orientation.signs box12134_6_gram171_run0 0 0 3 10 (-89930292986378) true = box12134_6_gram171_right := by decide +kernel

private def box12134_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram171_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073a043903140314398918381737081847143a787a3a893))).map Grid.toRows)
private def box12134_6_gram172_run0 : Option (Grid 12) := box12134_6_gram172_run0Rows.map Grid.ofRows
private theorem box12134_6_gram172_run0_eq : (box12134_6_gram171_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073a043903140314398918381737081847143a787a3a893)) = box12134_6_gram172_run0 := by decide +kernel

private theorem box12134_6_gram172_run : box12134_6_gram171_left.bind (run row12134Orientation.signs 15 0xa09490a340a3a073a043903140314398918381737081847143a787a3a893) = box12134_6_gram172_run0 :=
  box12134_6_gram172_run0_eq

def box12134_6_gram172 : Tree 12 := .close 15 0xa09490a340a3a073a043903140314398918381737081847143a787a3a893
private theorem box12134_6_gram172_checked : box12134_6_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram172_run (by decide +kernel)

private theorem box12134_6_gram173_run : box12134_6_gram171_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram171_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram171_right

private def box12134_6_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram171_right 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram173_left : Option (Grid 12) := box12134_6_gram173_leftRows.map Grid.ofRows
private theorem box12134_6_gram173_left_eq : splitChild? row12134Orientation.signs box12134_6_gram171_right 0 0 9 10 (89930292986377) false = box12134_6_gram173_left := by decide +kernel

private def box12134_6_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram171_right 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram173_right : Option (Grid 12) := box12134_6_gram173_rightRows.map Grid.ofRows
private theorem box12134_6_gram173_right_eq : splitChild? row12134Orientation.signs box12134_6_gram171_right 0 0 9 10 (89930292986377) true = box12134_6_gram173_right := by decide +kernel

private def box12134_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram173_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_6_gram174_run0 : Option (Grid 12) := box12134_6_gram174_run0Rows.map Grid.ofRows
private theorem box12134_6_gram174_run0_eq : (box12134_6_gram173_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_6_gram174_run0 := by decide +kernel

private theorem box12134_6_gram174_run : box12134_6_gram173_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_6_gram174_run0 :=
  box12134_6_gram174_run0_eq

private def box12134_6_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram174_run0 0 0 3 9 (171440842036842) false).map Grid.toRows)
private def box12134_6_gram174_left : Option (Grid 12) := box12134_6_gram174_leftRows.map Grid.ofRows
private theorem box12134_6_gram174_left_eq : splitChild? row12134Orientation.signs box12134_6_gram174_run0 0 0 3 9 (171440842036842) false = box12134_6_gram174_left := by decide +kernel

private def box12134_6_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram174_run0 0 0 3 9 (171440842036842) true).map Grid.toRows)
private def box12134_6_gram174_right : Option (Grid 12) := box12134_6_gram174_rightRows.map Grid.ofRows
private theorem box12134_6_gram174_right_eq : splitChild? row12134Orientation.signs box12134_6_gram174_run0 0 0 3 9 (171440842036842) true = box12134_6_gram174_right := by decide +kernel

private def box12134_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram174_left.bind (run row12134Orientation.signs 5 0xa9739731917497a39783))).map Grid.toRows)
private def box12134_6_gram175_run0 : Option (Grid 12) := box12134_6_gram175_run0Rows.map Grid.ofRows
private theorem box12134_6_gram175_run0_eq : (box12134_6_gram174_left.bind (run row12134Orientation.signs 5 0xa9739731917497a39783)) = box12134_6_gram175_run0 := by decide +kernel

private theorem box12134_6_gram175_run : box12134_6_gram174_left.bind (run row12134Orientation.signs 5 0xa9739731917497a39783) = box12134_6_gram175_run0 :=
  box12134_6_gram175_run0_eq

def box12134_6_gram175 : Tree 12 := .close 5 0xa9739731917497a39783
private theorem box12134_6_gram175_checked : box12134_6_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram174_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram175_run (by decide +kernel)

private def box12134_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram174_right.bind (run row12134Orientation.signs 12 0xa073a0917091903191a7a194917497a3a093978391839031))).map Grid.toRows)
private def box12134_6_gram176_run0 : Option (Grid 12) := box12134_6_gram176_run0Rows.map Grid.ofRows
private theorem box12134_6_gram176_run0_eq : (box12134_6_gram174_right.bind (run row12134Orientation.signs 12 0xa073a0917091903191a7a194917497a3a093978391839031)) = box12134_6_gram176_run0 := by decide +kernel

private theorem box12134_6_gram176_run : box12134_6_gram174_right.bind (run row12134Orientation.signs 12 0xa073a0917091903191a7a194917497a3a093978391839031) = box12134_6_gram176_run0 :=
  box12134_6_gram176_run0_eq

def box12134_6_gram176 : Tree 12 := .close 12 0xa073a0917091903191a7a194917497a3a093978391839031
private theorem box12134_6_gram176_checked : box12134_6_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram174_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram176_run (by decide +kernel)

def box12134_6_gram174 : Tree 12 := .split 2 0x87a3a893 3 9 (171440842036842) box12134_6_gram175 box12134_6_gram176
private theorem box12134_6_gram174_checked : box12134_6_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram173_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram174_run box12134_6_gram174_left_eq box12134_6_gram174_right_eq box12134_6_gram175_checked box12134_6_gram176_checked

private def box12134_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram173_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893))).map Grid.toRows)
private def box12134_6_gram177_run0 : Option (Grid 12) := box12134_6_gram177_run0Rows.map Grid.ofRows
private theorem box12134_6_gram177_run0_eq : (box12134_6_gram173_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893)) = box12134_6_gram177_run0 := by decide +kernel

private theorem box12134_6_gram177_run : box12134_6_gram173_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893) = box12134_6_gram177_run0 :=
  box12134_6_gram177_run0_eq

def box12134_6_gram177 : Tree 12 := .close 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893
private theorem box12134_6_gram177_checked : box12134_6_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram177_run (by decide +kernel)

def box12134_6_gram173 : Tree 12 := .split 0 0x0 9 10 (89930292986377) box12134_6_gram174 box12134_6_gram177
private theorem box12134_6_gram173_checked : box12134_6_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram171_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram173_run box12134_6_gram173_left_eq box12134_6_gram173_right_eq box12134_6_gram174_checked box12134_6_gram177_checked

def box12134_6_gram171 : Tree 12 := .split 3 0x873181939183 3 10 (-89930292986378) box12134_6_gram172 box12134_6_gram173
private theorem box12134_6_gram171_checked : box12134_6_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram171_run box12134_6_gram171_left_eq box12134_6_gram171_right_eq box12134_6_gram172_checked box12134_6_gram173_checked

private def box12134_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram170_right.bind (run row12134Orientation.signs 32 0xa87387a1a8718741a8908490a190a91090a4a194a094917490a38193a0939783a07387917081408184909174819397838791903140314310917490a39783a07370819741873140314398819397839183))).map Grid.toRows)
private def box12134_6_gram178_run0 : Option (Grid 12) := box12134_6_gram178_run0Rows.map Grid.ofRows
private theorem box12134_6_gram178_run0_eq : (box12134_6_gram170_right.bind (run row12134Orientation.signs 32 0xa87387a1a8718741a8908490a190a91090a4a194a094917490a38193a0939783a07387917081408184909174819397838791903140314310917490a39783a07370819741873140314398819397839183)) = box12134_6_gram178_run0 := by decide +kernel

private def box12134_6_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram178_run0.bind (run row12134Orientation.signs 8 0xa87387a1a8718741a8908490a190a910))).map Grid.toRows)
private def box12134_6_gram178_run32 : Option (Grid 12) := box12134_6_gram178_run32Rows.map Grid.ofRows
private theorem box12134_6_gram178_run32_eq : (box12134_6_gram178_run0.bind (run row12134Orientation.signs 8 0xa87387a1a8718741a8908490a190a910)) = box12134_6_gram178_run32 := by decide +kernel

private theorem box12134_6_gram178_run : box12134_6_gram170_right.bind (run row12134Orientation.signs 40 0xa87387a1a8718741a8908490a190a91090a4a194a094917490a38193a0939783a07387917081408184909174819397838791903140314310917490a39783a07370819741873140314398819397839183) = box12134_6_gram178_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0xa87387a1a8718741a8908490a190a91090a4a194a094917490a38193a0939783a07387917081408184909174819397838791903140314310917490a39783a07370819741873140314398819397839183 box12134_6_gram178_run0_eq (box12134_6_gram178_run32_eq)

def box12134_6_gram178 : Tree 12 := .close 40 0xa87387a1a8718741a8908490a190a91090a4a194a094917490a38193a0939783a07387917081408184909174819397838791903140314310917490a39783a07370819741873140314398819397839183
private theorem box12134_6_gram178_checked : box12134_6_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram178_run (by decide +kernel)

def box12134_6_gram170 : Tree 12 := .split 2 0x84b9b4a9 3 9 (183085206186909) box12134_6_gram171 box12134_6_gram178
private theorem box12134_6_gram170_checked : box12134_6_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram164_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram170_run box12134_6_gram170_left_eq box12134_6_gram170_right_eq box12134_6_gram171_checked box12134_6_gram178_checked

def box12134_6_gram164 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram165 box12134_6_gram170
private theorem box12134_6_gram164_checked : box12134_6_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram163_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram164_run box12134_6_gram164_left_eq box12134_6_gram164_right_eq box12134_6_gram165_checked box12134_6_gram170_checked

private theorem box12134_6_gram179_run : box12134_6_gram163_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram163_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram163_right

private def box12134_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram163_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram179_left : Option (Grid 12) := box12134_6_gram179_leftRows.map Grid.ofRows
private theorem box12134_6_gram179_left_eq : splitChild? row12134Orientation.signs box12134_6_gram163_right 0 0 9 10 (66641564686244) false = box12134_6_gram179_left := by decide +kernel

private def box12134_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram163_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram179_right : Option (Grid 12) := box12134_6_gram179_rightRows.map Grid.ofRows
private theorem box12134_6_gram179_right_eq : splitChild? row12134Orientation.signs box12134_6_gram163_right 0 0 9 10 (66641564686244) true = box12134_6_gram179_right := by decide +kernel

private def box12134_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram179_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_6_gram180_run0 : Option (Grid 12) := box12134_6_gram180_run0Rows.map Grid.ofRows
private theorem box12134_6_gram180_run0_eq : (box12134_6_gram179_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893)) = box12134_6_gram180_run0 := by decide +kernel

private theorem box12134_6_gram180_run : box12134_6_gram179_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893) = box12134_6_gram180_run0 :=
  box12134_6_gram180_run0_eq

private def box12134_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram180_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram180_left : Option (Grid 12) := box12134_6_gram180_leftRows.map Grid.ofRows
private theorem box12134_6_gram180_left_eq : splitChild? row12134Orientation.signs box12134_6_gram180_run0 0 0 3 9 (183085206186909) false = box12134_6_gram180_left := by decide +kernel

private def box12134_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram180_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram180_right : Option (Grid 12) := box12134_6_gram180_rightRows.map Grid.ofRows
private theorem box12134_6_gram180_right_eq : splitChild? row12134Orientation.signs box12134_6_gram180_run0 0 0 3 9 (183085206186909) true = box12134_6_gram180_right := by decide +kernel

private def box12134_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram180_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783))).map Grid.toRows)
private def box12134_6_gram181_run0 : Option (Grid 12) := box12134_6_gram181_run0Rows.map Grid.ofRows
private theorem box12134_6_gram181_run0_eq : (box12134_6_gram180_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783)) = box12134_6_gram181_run0 := by decide +kernel

private theorem box12134_6_gram181_run : box12134_6_gram180_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783) = box12134_6_gram181_run0 :=
  box12134_6_gram181_run0_eq

def box12134_6_gram181 : Tree 12 := .close 5 0x304143a9439191749783
private theorem box12134_6_gram181_checked : box12134_6_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram181_run (by decide +kernel)

private def box12134_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram180_right.bind (run row12134Orientation.signs 12 0x91a7a197a9b4a194917497839741b4a9a9b487a3a8939183))).map Grid.toRows)
private def box12134_6_gram182_run0 : Option (Grid 12) := box12134_6_gram182_run0Rows.map Grid.ofRows
private theorem box12134_6_gram182_run0_eq : (box12134_6_gram180_right.bind (run row12134Orientation.signs 12 0x91a7a197a9b4a194917497839741b4a9a9b487a3a8939183)) = box12134_6_gram182_run0 := by decide +kernel

private theorem box12134_6_gram182_run : box12134_6_gram180_right.bind (run row12134Orientation.signs 12 0x91a7a197a9b4a194917497839741b4a9a9b487a3a8939183) = box12134_6_gram182_run0 :=
  box12134_6_gram182_run0_eq

def box12134_6_gram182 : Tree 12 := .close 12 0x91a7a197a9b4a194917497839741b4a9a9b487a3a8939183
private theorem box12134_6_gram182_checked : box12134_6_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram182_run (by decide +kernel)

def box12134_6_gram180 : Tree 12 := .split 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893 3 9 (183085206186909) box12134_6_gram181 box12134_6_gram182
private theorem box12134_6_gram180_checked : box12134_6_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram179_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram180_run box12134_6_gram180_left_eq box12134_6_gram180_right_eq box12134_6_gram181_checked box12134_6_gram182_checked

private def box12134_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram179_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_6_gram183_run0 : Option (Grid 12) := box12134_6_gram183_run0Rows.map Grid.ofRows
private theorem box12134_6_gram183_run0_eq : (box12134_6_gram179_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_6_gram183_run0 := by decide +kernel

private theorem box12134_6_gram183_run : box12134_6_gram179_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_6_gram183_run0 :=
  box12134_6_gram183_run0_eq

private def box12134_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram183_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram183_left : Option (Grid 12) := box12134_6_gram183_leftRows.map Grid.ofRows
private theorem box12134_6_gram183_left_eq : splitChild? row12134Orientation.signs box12134_6_gram183_run0 0 0 3 9 (183085206186909) false = box12134_6_gram183_left := by decide +kernel

private def box12134_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram183_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram183_right : Option (Grid 12) := box12134_6_gram183_rightRows.map Grid.ofRows
private theorem box12134_6_gram183_right_eq : splitChild? row12134Orientation.signs box12134_6_gram183_run0 0 0 3 9 (183085206186909) true = box12134_6_gram183_right := by decide +kernel

private def box12134_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183))).map Grid.toRows)
private def box12134_6_gram184_run0 : Option (Grid 12) := box12134_6_gram184_run0Rows.map Grid.ofRows
private theorem box12134_6_gram184_run0_eq : (box12134_6_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183)) = box12134_6_gram184_run0 := by decide +kernel

private theorem box12134_6_gram184_run : box12134_6_gram183_left.bind (run row12134Orientation.signs 3 0x708181939183) = box12134_6_gram184_run0 :=
  box12134_6_gram184_run0_eq

private def box12134_6_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram184_run0 0 0 3 10 (-43352836386112) false).map Grid.toRows)
private def box12134_6_gram184_left : Option (Grid 12) := box12134_6_gram184_leftRows.map Grid.ofRows
private theorem box12134_6_gram184_left_eq : splitChild? row12134Orientation.signs box12134_6_gram184_run0 0 0 3 10 (-43352836386112) false = box12134_6_gram184_left := by decide +kernel

private def box12134_6_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram184_run0 0 0 3 10 (-43352836386112) true).map Grid.toRows)
private def box12134_6_gram184_right : Option (Grid 12) := box12134_6_gram184_rightRows.map Grid.ofRows
private theorem box12134_6_gram184_right_eq : splitChild? row12134Orientation.signs box12134_6_gram184_run0 0 0 3 10 (-43352836386112) true = box12134_6_gram184_right := by decide +kernel

private def box12134_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram184_left.bind (run row12134Orientation.signs 4 0x978387a3a893a073))).map Grid.toRows)
private def box12134_6_gram185_run0 : Option (Grid 12) := box12134_6_gram185_run0Rows.map Grid.ofRows
private theorem box12134_6_gram185_run0_eq : (box12134_6_gram184_left.bind (run row12134Orientation.signs 4 0x978387a3a893a073)) = box12134_6_gram185_run0 := by decide +kernel

private theorem box12134_6_gram185_run : box12134_6_gram184_left.bind (run row12134Orientation.signs 4 0x978387a3a893a073) = box12134_6_gram185_run0 :=
  box12134_6_gram185_run0_eq

private def box12134_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram185_run0 0 0 9 10 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram185_left : Option (Grid 12) := box12134_6_gram185_leftRows.map Grid.ofRows
private theorem box12134_6_gram185_left_eq : splitChild? row12134Orientation.signs box12134_6_gram185_run0 0 0 9 10 (89930292986377) false = box12134_6_gram185_left := by decide +kernel

private def box12134_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram185_run0 0 0 9 10 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram185_right : Option (Grid 12) := box12134_6_gram185_rightRows.map Grid.ofRows
private theorem box12134_6_gram185_right_eq : splitChild? row12134Orientation.signs box12134_6_gram185_run0 0 0 9 10 (89930292986377) true = box12134_6_gram185_right := by decide +kernel

private def box12134_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram185_left.bind (run row12134Orientation.signs 25 0x9431431040a990a4a0949041403190a3a0734391709190314310917497a397834081403184b9b8a9b4a943a987a390a3a893))).map Grid.toRows)
private def box12134_6_gram186_run0 : Option (Grid 12) := box12134_6_gram186_run0Rows.map Grid.ofRows
private theorem box12134_6_gram186_run0_eq : (box12134_6_gram185_left.bind (run row12134Orientation.signs 25 0x9431431040a990a4a0949041403190a3a0734391709190314310917497a397834081403184b9b8a9b4a943a987a390a3a893)) = box12134_6_gram186_run0 := by decide +kernel

private theorem box12134_6_gram186_run : box12134_6_gram185_left.bind (run row12134Orientation.signs 25 0x9431431040a990a4a0949041403190a3a0734391709190314310917497a397834081403184b9b8a9b4a943a987a390a3a893) = box12134_6_gram186_run0 :=
  box12134_6_gram186_run0_eq

def box12134_6_gram186 : Tree 12 := .close 25 0x9431431040a990a4a0949041403190a3a0734391709190314310917497a397834081403184b9b8a9b4a943a987a390a3a893
private theorem box12134_6_gram186_checked : box12134_6_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram185_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram186_run (by decide +kernel)

private def box12134_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram185_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819041403143a9819343919174974197a3))).map Grid.toRows)
private def box12134_6_gram187_run0 : Option (Grid 12) := box12134_6_gram187_run0Rows.map Grid.ofRows
private theorem box12134_6_gram187_run0_eq : (box12134_6_gram185_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819041403143a9819343919174974197a3)) = box12134_6_gram187_run0 := by decide +kernel

private theorem box12134_6_gram187_run : box12134_6_gram185_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819041403143a9819343919174974197a3) = box12134_6_gram187_run0 :=
  box12134_6_gram187_run0_eq

def box12134_6_gram187 : Tree 12 := .close 14 0x431040a9a09490a3a07370819041403143a9819343919174974197a3
private theorem box12134_6_gram187_checked : box12134_6_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram187_run (by decide +kernel)

def box12134_6_gram185 : Tree 12 := .split 4 0x978387a3a893a073 9 10 (89930292986377) box12134_6_gram186 box12134_6_gram187
private theorem box12134_6_gram185_checked : box12134_6_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram185_run box12134_6_gram185_left_eq box12134_6_gram185_right_eq box12134_6_gram186_checked box12134_6_gram187_checked

private def box12134_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram184_right.bind (run row12134Orientation.signs 16 0x431043a993a4a394a943403143104031431043a9439140319174978343a787a3))).map Grid.toRows)
private def box12134_6_gram188_run0 : Option (Grid 12) := box12134_6_gram188_run0Rows.map Grid.ofRows
private theorem box12134_6_gram188_run0_eq : (box12134_6_gram184_right.bind (run row12134Orientation.signs 16 0x431043a993a4a394a943403143104031431043a9439140319174978343a787a3)) = box12134_6_gram188_run0 := by decide +kernel

private theorem box12134_6_gram188_run : box12134_6_gram184_right.bind (run row12134Orientation.signs 16 0x431043a993a4a394a943403143104031431043a9439140319174978343a787a3) = box12134_6_gram188_run0 :=
  box12134_6_gram188_run0_eq

def box12134_6_gram188 : Tree 12 := .close 16 0x431043a993a4a394a943403143104031431043a9439140319174978343a787a3
private theorem box12134_6_gram188_checked : box12134_6_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram184_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram188_run (by decide +kernel)

def box12134_6_gram184 : Tree 12 := .split 3 0x708181939183 3 10 (-43352836386112) box12134_6_gram185 box12134_6_gram188
private theorem box12134_6_gram184_checked : box12134_6_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram184_run box12134_6_gram184_left_eq box12134_6_gram184_right_eq box12134_6_gram185_checked box12134_6_gram188_checked

private def box12134_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram183_right.bind (run row12134Orientation.signs 32 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a09370934391904190314031431064baa697649791749783879143914081849091748193978387919031403143109174978397418731403143988193978391839083))).map Grid.toRows)
private def box12134_6_gram189_run0 : Option (Grid 12) := box12134_6_gram189_run0Rows.map Grid.ofRows
private theorem box12134_6_gram189_run0_eq : (box12134_6_gram183_right.bind (run row12134Orientation.signs 32 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a09370934391904190314031431064baa697649791749783879143914081849091748193978387919031403143109174978397418731403143988193978391839083)) = box12134_6_gram189_run0 := by decide +kernel

private def box12134_6_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram189_run0.bind (run row12134Orientation.signs 26 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a093))).map Grid.toRows)
private def box12134_6_gram189_run32 : Option (Grid 12) := box12134_6_gram189_run32Rows.map Grid.ofRows
private theorem box12134_6_gram189_run32_eq : (box12134_6_gram189_run0.bind (run row12134Orientation.signs 26 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a093)) = box12134_6_gram189_run32 := by decide +kernel

private theorem box12134_6_gram189_run : box12134_6_gram183_right.bind (run row12134Orientation.signs 58 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a09370934391904190314031431064baa697649791749783879143914081849091748193978387919031403143109174978397418731403143988193978391839083) = box12134_6_gram189_run32 :=
  run_from_eq row12134Orientation.signs 32 26 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a09370934391904190314031431064baa697649791749783879143914081849091748193978387919031403143109174978397418731403143988193978391839083 box12134_6_gram189_run0_eq (box12134_6_gram189_run32_eq)

def box12134_6_gram189 : Tree 12 := .close 58 0x40ba40a7b076b0a470a4b794a09460848674a074709397837483a073847187419341904140318490a3204310a210a0948193a09370934391904190314031431064baa697649791749783879143914081849091748193978387919031403143109174978397418731403143988193978391839083
private theorem box12134_6_gram189_checked : box12134_6_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram183_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram189_run (by decide +kernel)

def box12134_6_gram183 : Tree 12 := .split 2 0x84b9b4a9 3 9 (183085206186909) box12134_6_gram184 box12134_6_gram189
private theorem box12134_6_gram183_checked : box12134_6_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram179_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram183_run box12134_6_gram183_left_eq box12134_6_gram183_right_eq box12134_6_gram184_checked box12134_6_gram189_checked

def box12134_6_gram179 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram180 box12134_6_gram183
private theorem box12134_6_gram179_checked : box12134_6_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram163_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram179_run box12134_6_gram179_left_eq box12134_6_gram179_right_eq box12134_6_gram180_checked box12134_6_gram183_checked

def box12134_6_gram163 : Tree 12 := .split 0 0x0 3 10 (-66641564686245) box12134_6_gram164 box12134_6_gram179
private theorem box12134_6_gram163_checked : box12134_6_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram163_run box12134_6_gram163_left_eq box12134_6_gram163_right_eq box12134_6_gram164_checked box12134_6_gram179_checked

def box12134_6_gram133 : Tree 12 := .split 1 0x97a4 3 9 (159796477886776) box12134_6_gram134 box12134_6_gram163
theorem box12134_6_gram133_checked : box12134_6_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram133_run box12134_6_gram133_left_eq box12134_6_gram133_right_eq box12134_6_gram134_checked box12134_6_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
