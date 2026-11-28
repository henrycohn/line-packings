module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram138_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_5_gram139_run0 : Option (Grid 12) := box12134_5_gram139_run0Rows.map Grid.ofRows
private theorem box12134_5_gram139_run0_eq : (box12134_5_gram138_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_5_gram139_run0 := by decide +kernel

private theorem box12134_5_gram139_run : box12134_5_gram138_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_5_gram139_run0 :=
  box12134_5_gram139_run0_eq

private def box12134_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_run0 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram139_left : Option (Grid 12) := box12134_5_gram139_leftRows.map Grid.ofRows
private theorem box12134_5_gram139_left_eq : splitChild? row12134Orientation.signs box12134_5_gram139_run0 0 0 3 9 (159249262494504) false = box12134_5_gram139_left := by decide +kernel

private def box12134_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_run0 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram139_right : Option (Grid 12) := box12134_5_gram139_rightRows.map Grid.ofRows
private theorem box12134_5_gram139_right_eq : splitChild? row12134Orientation.signs box12134_5_gram139_run0 0 0 3 9 (159249262494504) true = box12134_5_gram139_right := by decide +kernel

private theorem box12134_5_gram140_run : box12134_5_gram139_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram139_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram139_left

private def box12134_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_left 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram140_left : Option (Grid 12) := box12134_5_gram140_leftRows.map Grid.ofRows
private theorem box12134_5_gram140_left_eq : splitChild? row12134Orientation.signs box12134_5_gram139_left 0 0 3 10 (-65738790323292) false = box12134_5_gram140_left := by decide +kernel

private def box12134_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_left 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram140_right : Option (Grid 12) := box12134_5_gram140_rightRows.map Grid.ofRows
private theorem box12134_5_gram140_right_eq : splitChild? row12134Orientation.signs box12134_5_gram139_left 0 0 3 10 (-65738790323292) true = box12134_5_gram140_right := by decide +kernel

private theorem box12134_5_gram141_run : box12134_5_gram140_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram140_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram140_left

private def box12134_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram140_left 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram141_left : Option (Grid 12) := box12134_5_gram141_leftRows.map Grid.ofRows
private theorem box12134_5_gram141_left_eq : splitChild? row12134Orientation.signs box12134_5_gram140_left 0 0 9 10 (65738790323292) false = box12134_5_gram141_left := by decide +kernel

private def box12134_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram140_left 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram141_right : Option (Grid 12) := box12134_5_gram141_rightRows.map Grid.ofRows
private theorem box12134_5_gram141_right_eq : splitChild? row12134Orientation.signs box12134_5_gram140_left 0 0 9 10 (65738790323292) true = box12134_5_gram141_right := by decide +kernel

private def box12134_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram141_left.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b3a7b1a4b794a194917484939783403187404310b4a9b3a984934031431043a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_5_gram142_run0 : Option (Grid 12) := box12134_5_gram142_run0Rows.map Grid.ofRows
private theorem box12134_5_gram142_run0_eq : (box12134_5_gram141_left.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b3a7b1a4b794a194917484939783403187404310b4a9b3a984934031431043a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4)) = box12134_5_gram142_run0 := by decide +kernel

private def box12134_5_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram142_run0.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b381939783))).map Grid.toRows)
private def box12134_5_gram142_run32 : Option (Grid 12) := box12134_5_gram142_run32Rows.map Grid.ofRows
private theorem box12134_5_gram142_run32_eq : (box12134_5_gram142_run0.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b381939783)) = box12134_5_gram142_run32 := by decide +kernel

private def box12134_5_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram142_run32.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4))).map Grid.toRows)
private def box12134_5_gram142_run64 : Option (Grid 12) := box12134_5_gram142_run64Rows.map Grid.ofRows
private theorem box12134_5_gram142_run64_eq : (box12134_5_gram142_run32.bind (run row12134Orientation.signs 32 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4)) = box12134_5_gram142_run64 := by decide +kernel

private def box12134_5_gram142_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram142_run64.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_5_gram142_run96 : Option (Grid 12) := box12134_5_gram142_run96Rows.map Grid.ofRows
private theorem box12134_5_gram142_run96_eq : (box12134_5_gram142_run64.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_5_gram142_run96 := by decide +kernel

private theorem box12134_5_gram142_run : box12134_5_gram141_left.bind (run row12134Orientation.signs 97 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b3a7b1a4b794a194917484939783403187404310b4a9b3a984934031431043a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4) = box12134_5_gram142_run96 :=
  run_from_eq row12134Orientation.signs 32 65 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b3a7b1a4b794a194917484939783403187404310b4a9b3a984934031431043a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4 box12134_5_gram142_run0_eq (run_from_eq row12134Orientation.signs 32 33 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b381939783 box12134_5_gram142_run32_eq (run_from_eq row12134Orientation.signs 32 1 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4 box12134_5_gram142_run64_eq (box12134_5_gram142_run96_eq)))

private def box12134_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram142_run96 0 0 3 9 (145599487936062) false).map Grid.toRows)
private def box12134_5_gram142_left : Option (Grid 12) := box12134_5_gram142_leftRows.map Grid.ofRows
private theorem box12134_5_gram142_left_eq : splitChild? row12134Orientation.signs box12134_5_gram142_run96 0 0 3 9 (145599487936062) false = box12134_5_gram142_left := by decide +kernel

private def box12134_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram142_run96 0 0 3 9 (145599487936062) true).map Grid.toRows)
private def box12134_5_gram142_right : Option (Grid 12) := box12134_5_gram142_rightRows.map Grid.ofRows
private theorem box12134_5_gram142_right_eq : splitChild? row12134Orientation.signs box12134_5_gram142_run96 0 0 3 9 (145599487936062) true = box12134_5_gram142_right := by decide +kernel

private def box12134_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram142_left.bind (run row12134Orientation.signs 3 0xb23121303210))).map Grid.toRows)
private def box12134_5_gram143_run0 : Option (Grid 12) := box12134_5_gram143_run0Rows.map Grid.ofRows
private theorem box12134_5_gram143_run0_eq : (box12134_5_gram142_left.bind (run row12134Orientation.signs 3 0xb23121303210)) = box12134_5_gram143_run0 := by decide +kernel

private theorem box12134_5_gram143_run : box12134_5_gram142_left.bind (run row12134Orientation.signs 3 0xb23121303210) = box12134_5_gram143_run0 :=
  box12134_5_gram143_run0_eq

def box12134_5_gram143 : Tree 12 := .close 3 0xb23121303210
private theorem box12134_5_gram143_checked : box12134_5_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram143_run (by decide +kernel)

private def box12134_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram142_right.bind (run row12134Orientation.signs 3 0xb23121303210))).map Grid.toRows)
private def box12134_5_gram144_run0 : Option (Grid 12) := box12134_5_gram144_run0Rows.map Grid.ofRows
private theorem box12134_5_gram144_run0_eq : (box12134_5_gram142_right.bind (run row12134Orientation.signs 3 0xb23121303210)) = box12134_5_gram144_run0 := by decide +kernel

private theorem box12134_5_gram144_run : box12134_5_gram142_right.bind (run row12134Orientation.signs 3 0xb23121303210) = box12134_5_gram144_run0 :=
  box12134_5_gram144_run0_eq

def box12134_5_gram144 : Tree 12 := .close 3 0xb23121303210
private theorem box12134_5_gram144_checked : box12134_5_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram144_run (by decide +kernel)

def box12134_5_gram142 : Tree 12 := .split 97 0xb3a7a397b276b1a4b794a1949174a1b321b397a397838791b3a9b3a7a39772b6b276a9b4b1a491a4a1b3b7a397838791b7a9b4a9b3a9b3a7a19772b6a9b4b1a491a4b7949174a1b3819397838791b4a9b3a9b3a7a197a9b4b1a491a4b794a1949174a1b3819397838791b4a9b3a9b3a7a9b4b1a491a4b794a1949174a1b3819397838740b3a7b1a4b794a194917484939783403187404310b4a9b3a984934031431043a9a9b440314310b4a943a9a9b4b3944031b4a943a9a9b4b4a9a9b4b4a997a4 3 9 (145599487936062) box12134_5_gram143 box12134_5_gram144
private theorem box12134_5_gram142_checked : box12134_5_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram142_run box12134_5_gram142_left_eq box12134_5_gram142_right_eq box12134_5_gram143_checked box12134_5_gram144_checked

private def box12134_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_5_gram145_run0 : Option (Grid 12) := box12134_5_gram145_run0Rows.map Grid.ofRows
private theorem box12134_5_gram145_run0_eq : (box12134_5_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_5_gram145_run0 := by decide +kernel

private theorem box12134_5_gram145_run : box12134_5_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_5_gram145_run0 :=
  box12134_5_gram145_run0_eq

private def box12134_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram145_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram145_left : Option (Grid 12) := box12134_5_gram145_leftRows.map Grid.ofRows
private theorem box12134_5_gram145_left_eq : splitChild? row12134Orientation.signs box12134_5_gram145_run0 0 0 3 9 (135871644451701) false = box12134_5_gram145_left := by decide +kernel

private def box12134_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram145_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram145_right : Option (Grid 12) := box12134_5_gram145_rightRows.map Grid.ofRows
private theorem box12134_5_gram145_right_eq : splitChild? row12134Orientation.signs box12134_5_gram145_run0 0 0 3 9 (135871644451701) true = box12134_5_gram145_right := by decide +kernel

private theorem box12134_5_gram146_run : box12134_5_gram145_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram145_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram145_left

private def box12134_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram145_left 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram146_left : Option (Grid 12) := box12134_5_gram146_leftRows.map Grid.ofRows
private theorem box12134_5_gram146_left_eq : splitChild? row12134Orientation.signs box12134_5_gram145_left 0 0 3 10 (-89116408366095) false = box12134_5_gram146_left := by decide +kernel

private def box12134_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram145_left 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram146_right : Option (Grid 12) := box12134_5_gram146_rightRows.map Grid.ofRows
private theorem box12134_5_gram146_right_eq : splitChild? row12134Orientation.signs box12134_5_gram145_left 0 0 3 10 (-89116408366095) true = box12134_5_gram146_right := by decide +kernel

private def box12134_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram146_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_5_gram147_run0 : Option (Grid 12) := box12134_5_gram147_run0Rows.map Grid.ofRows
private theorem box12134_5_gram147_run0_eq : (box12134_5_gram146_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893)) = box12134_5_gram147_run0 := by decide +kernel

private theorem box12134_5_gram147_run : box12134_5_gram146_left.bind (run row12134Orientation.signs 7 0x97bab79497839183817387a3a893) = box12134_5_gram147_run0 :=
  box12134_5_gram147_run0_eq

private def box12134_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram147_run0 0 0 9 10 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram147_left : Option (Grid 12) := box12134_5_gram147_leftRows.map Grid.ofRows
private theorem box12134_5_gram147_left_eq : splitChild? row12134Orientation.signs box12134_5_gram147_run0 0 0 9 10 (89116408366095) false = box12134_5_gram147_left := by decide +kernel

private def box12134_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram147_run0 0 0 9 10 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram147_right : Option (Grid 12) := box12134_5_gram147_rightRows.map Grid.ofRows
private theorem box12134_5_gram147_right_eq : splitChild? row12134Orientation.signs box12134_5_gram147_run0 0 0 9 10 (89116408366095) true = box12134_5_gram147_right := by decide +kernel

private def box12134_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram147_left.bind (run row12134Orientation.signs 8 0x31bab3a7a19797a4b794b194917497a3))).map Grid.toRows)
private def box12134_5_gram148_run0 : Option (Grid 12) := box12134_5_gram148_run0Rows.map Grid.ofRows
private theorem box12134_5_gram148_run0_eq : (box12134_5_gram147_left.bind (run row12134Orientation.signs 8 0x31bab3a7a19797a4b794b194917497a3)) = box12134_5_gram148_run0 := by decide +kernel

private theorem box12134_5_gram148_run : box12134_5_gram147_left.bind (run row12134Orientation.signs 8 0x31bab3a7a19797a4b794b194917497a3) = box12134_5_gram148_run0 :=
  box12134_5_gram148_run0_eq

def box12134_5_gram148 : Tree 12 := .close 8 0x31bab3a7a19797a4b794b194917497a3
private theorem box12134_5_gram148_checked : box12134_5_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram148_run (by decide +kernel)

private def box12134_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram147_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_5_gram149_run0 : Option (Grid 12) := box12134_5_gram149_run0Rows.map Grid.ofRows
private theorem box12134_5_gram149_run0_eq : (box12134_5_gram147_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_5_gram149_run0 := by decide +kernel

private theorem box12134_5_gram149_run : box12134_5_gram147_right.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_5_gram149_run0 :=
  box12134_5_gram149_run0_eq

def box12134_5_gram149 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_5_gram149_checked : box12134_5_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram149_run (by decide +kernel)

def box12134_5_gram147 : Tree 12 := .split 7 0x97bab79497839183817387a3a893 9 10 (89116408366095) box12134_5_gram148 box12134_5_gram149
private theorem box12134_5_gram147_checked : box12134_5_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram147_run box12134_5_gram147_left_eq box12134_5_gram147_right_eq box12134_5_gram148_checked box12134_5_gram149_checked

private def box12134_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram146_right.bind (run row12134Orientation.signs 21 0xa3b9b3a9b3a7b794b39497838731431043b9819343914031917497bab3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_5_gram150_run0 : Option (Grid 12) := box12134_5_gram150_run0Rows.map Grid.ofRows
private theorem box12134_5_gram150_run0_eq : (box12134_5_gram146_right.bind (run row12134Orientation.signs 21 0xa3b9b3a9b3a7b794b39497838731431043b9819343914031917497bab3a7b794b394978343a987a3a893)) = box12134_5_gram150_run0 := by decide +kernel

private theorem box12134_5_gram150_run : box12134_5_gram146_right.bind (run row12134Orientation.signs 21 0xa3b9b3a9b3a7b794b39497838731431043b9819343914031917497bab3a7b794b394978343a987a3a893) = box12134_5_gram150_run0 :=
  box12134_5_gram150_run0_eq

def box12134_5_gram150 : Tree 12 := .close 21 0xa3b9b3a9b3a7b794b39497838731431043b9819343914031917497bab3a7b794b394978343a987a3a893
private theorem box12134_5_gram150_checked : box12134_5_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram146_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram150_run (by decide +kernel)

def box12134_5_gram146 : Tree 12 := .split 0 0x0 3 10 (-89116408366095) box12134_5_gram147 box12134_5_gram150
private theorem box12134_5_gram146_checked : box12134_5_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram146_run box12134_5_gram146_left_eq box12134_5_gram146_right_eq box12134_5_gram147_checked box12134_5_gram150_checked

private def box12134_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram145_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_5_gram151_run0 : Option (Grid 12) := box12134_5_gram151_run0Rows.map Grid.ofRows
private theorem box12134_5_gram151_run0_eq : (box12134_5_gram145_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_5_gram151_run0 := by decide +kernel

private theorem box12134_5_gram151_run : box12134_5_gram145_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_5_gram151_run0 :=
  box12134_5_gram151_run0_eq

private def box12134_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram151_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram151_left : Option (Grid 12) := box12134_5_gram151_leftRows.map Grid.ofRows
private theorem box12134_5_gram151_left_eq : splitChild? row12134Orientation.signs box12134_5_gram151_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram151_left := by decide +kernel

private def box12134_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram151_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram151_right : Option (Grid 12) := box12134_5_gram151_rightRows.map Grid.ofRows
private theorem box12134_5_gram151_right_eq : splitChild? row12134Orientation.signs box12134_5_gram151_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram151_right := by decide +kernel

private def box12134_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram151_left.bind (run row12134Orientation.signs 19 0xa094a07340314310439890a4708490a38493a07370818471403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_5_gram152_run0 : Option (Grid 12) := box12134_5_gram152_run0Rows.map Grid.ofRows
private theorem box12134_5_gram152_run0_eq : (box12134_5_gram151_left.bind (run row12134Orientation.signs 19 0xa094a07340314310439890a4708490a38493a07370818471403143988173847143a787a3a893)) = box12134_5_gram152_run0 := by decide +kernel

private theorem box12134_5_gram152_run : box12134_5_gram151_left.bind (run row12134Orientation.signs 19 0xa094a07340314310439890a4708490a38493a07370818471403143988173847143a787a3a893) = box12134_5_gram152_run0 :=
  box12134_5_gram152_run0_eq

def box12134_5_gram152 : Tree 12 := .close 19 0xa094a07340314310439890a4708490a38493a07370818471403143988173847143a787a3a893
private theorem box12134_5_gram152_checked : box12134_5_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram152_run (by decide +kernel)

private def box12134_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram151_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_5_gram153_run0 : Option (Grid 12) := box12134_5_gram153_run0Rows.map Grid.ofRows
private theorem box12134_5_gram153_run0_eq : (box12134_5_gram151_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_5_gram153_run0 := by decide +kernel

private theorem box12134_5_gram153_run : box12134_5_gram151_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_5_gram153_run0 :=
  box12134_5_gram153_run0_eq

private def box12134_5_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram153_run0 0 0 9 10 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram153_left : Option (Grid 12) := box12134_5_gram153_leftRows.map Grid.ofRows
private theorem box12134_5_gram153_left_eq : splitChild? row12134Orientation.signs box12134_5_gram153_run0 0 0 9 10 (89116408366095) false = box12134_5_gram153_left := by decide +kernel

private def box12134_5_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram153_run0 0 0 9 10 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram153_right : Option (Grid 12) := box12134_5_gram153_rightRows.map Grid.ofRows
private theorem box12134_5_gram153_right_eq : splitChild? row12134Orientation.signs box12134_5_gram153_run0 0 0 9 10 (89116408366095) true = box12134_5_gram153_right := by decide +kernel

private def box12134_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram153_left.bind (run row12134Orientation.signs 13 0xa093a0737091904197319031403143109174403143a997a497a3))).map Grid.toRows)
private def box12134_5_gram154_run0 : Option (Grid 12) := box12134_5_gram154_run0Rows.map Grid.ofRows
private theorem box12134_5_gram154_run0_eq : (box12134_5_gram153_left.bind (run row12134Orientation.signs 13 0xa093a0737091904197319031403143109174403143a997a497a3)) = box12134_5_gram154_run0 := by decide +kernel

private theorem box12134_5_gram154_run : box12134_5_gram153_left.bind (run row12134Orientation.signs 13 0xa093a0737091904197319031403143109174403143a997a497a3) = box12134_5_gram154_run0 :=
  box12134_5_gram154_run0_eq

def box12134_5_gram154 : Tree 12 := .close 13 0xa093a0737091904197319031403143109174403143a997a497a3
private theorem box12134_5_gram154_checked : box12134_5_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram153_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram154_run (by decide +kernel)

private def box12134_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram153_right.bind (run row12134Orientation.signs 17 0xa09490a34031431043bab3a9b3a790a4b394a073a04370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_5_gram155_run0 : Option (Grid 12) := box12134_5_gram155_run0Rows.map Grid.ofRows
private theorem box12134_5_gram155_run0_eq : (box12134_5_gram153_right.bind (run row12134Orientation.signs 17 0xa09490a34031431043bab3a9b3a790a4b394a073a04370814031b4a943a987a3a893)) = box12134_5_gram155_run0 := by decide +kernel

private theorem box12134_5_gram155_run : box12134_5_gram153_right.bind (run row12134Orientation.signs 17 0xa09490a34031431043bab3a9b3a790a4b394a073a04370814031b4a943a987a3a893) = box12134_5_gram155_run0 :=
  box12134_5_gram155_run0_eq

def box12134_5_gram155 : Tree 12 := .close 17 0xa09490a34031431043bab3a9b3a790a4b394a073a04370814031b4a943a987a3a893
private theorem box12134_5_gram155_checked : box12134_5_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram153_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram155_run (by decide +kernel)

def box12134_5_gram153 : Tree 12 := .split 3 0x978387a3a893 9 10 (89116408366095) box12134_5_gram154 box12134_5_gram155
private theorem box12134_5_gram153_checked : box12134_5_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram153_run box12134_5_gram153_left_eq box12134_5_gram153_right_eq box12134_5_gram154_checked box12134_5_gram155_checked

def box12134_5_gram151 : Tree 12 := .split 1 0x8193 3 10 (-89116408366095) box12134_5_gram152 box12134_5_gram153
private theorem box12134_5_gram151_checked : box12134_5_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram151_run box12134_5_gram151_left_eq box12134_5_gram151_right_eq box12134_5_gram152_checked box12134_5_gram153_checked

def box12134_5_gram145 : Tree 12 := .split 1 0xb4a9 3 9 (135871644451701) box12134_5_gram146 box12134_5_gram151
private theorem box12134_5_gram145_checked : box12134_5_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram141_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram145_run box12134_5_gram145_left_eq box12134_5_gram145_right_eq box12134_5_gram146_checked box12134_5_gram151_checked

def box12134_5_gram141 : Tree 12 := .split 0 0x0 9 10 (65738790323292) box12134_5_gram142 box12134_5_gram145
private theorem box12134_5_gram141_checked : box12134_5_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram141_run box12134_5_gram141_left_eq box12134_5_gram141_right_eq box12134_5_gram142_checked box12134_5_gram145_checked

private theorem box12134_5_gram156_run : box12134_5_gram140_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram140_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram140_right

private def box12134_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram140_right 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram156_left : Option (Grid 12) := box12134_5_gram156_leftRows.map Grid.ofRows
private theorem box12134_5_gram156_left_eq : splitChild? row12134Orientation.signs box12134_5_gram140_right 0 0 9 10 (65738790323292) false = box12134_5_gram156_left := by decide +kernel

private def box12134_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram140_right 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram156_right : Option (Grid 12) := box12134_5_gram156_rightRows.map Grid.ofRows
private theorem box12134_5_gram156_right_eq : splitChild? row12134Orientation.signs box12134_5_gram140_right 0 0 9 10 (65738790323292) true = box12134_5_gram156_right := by decide +kernel

private def box12134_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram156_left.bind (run row12134Orientation.signs 23 0xa094a0739073a0437043904140314310a39440314310403143a9a9b44391b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_5_gram157_run0 : Option (Grid 12) := box12134_5_gram157_run0Rows.map Grid.ofRows
private theorem box12134_5_gram157_run0_eq : (box12134_5_gram156_left.bind (run row12134Orientation.signs 23 0xa094a0739073a0437043904140314310a39440314310403143a9a9b44391b4a9a9b491749783b4a997a487a3a893)) = box12134_5_gram157_run0 := by decide +kernel

private theorem box12134_5_gram157_run : box12134_5_gram156_left.bind (run row12134Orientation.signs 23 0xa094a0739073a0437043904140314310a39440314310403143a9a9b44391b4a9a9b491749783b4a997a487a3a893) = box12134_5_gram157_run0 :=
  box12134_5_gram157_run0_eq

def box12134_5_gram157 : Tree 12 := .close 23 0xa094a0739073a0437043904140314310a39440314310403143a9a9b44391b4a9a9b491749783b4a997a487a3a893
private theorem box12134_5_gram157_checked : box12134_5_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram156_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram157_run (by decide +kernel)

private def box12134_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram156_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_5_gram158_run0 : Option (Grid 12) := box12134_5_gram158_run0Rows.map Grid.ofRows
private theorem box12134_5_gram158_run0_eq : (box12134_5_gram156_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_5_gram158_run0 := by decide +kernel

private theorem box12134_5_gram158_run : box12134_5_gram156_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_5_gram158_run0 :=
  box12134_5_gram158_run0_eq

private def box12134_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram158_left : Option (Grid 12) := box12134_5_gram158_leftRows.map Grid.ofRows
private theorem box12134_5_gram158_left_eq : splitChild? row12134Orientation.signs box12134_5_gram158_run0 0 0 3 9 (135871644451701) false = box12134_5_gram158_left := by decide +kernel

private def box12134_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram158_right : Option (Grid 12) := box12134_5_gram158_rightRows.map Grid.ofRows
private theorem box12134_5_gram158_right_eq : splitChild? row12134Orientation.signs box12134_5_gram158_run0 0 0 3 9 (135871644451701) true = box12134_5_gram158_right := by decide +kernel

private theorem box12134_5_gram159_run : box12134_5_gram158_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram158_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram158_left

private def box12134_5_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_left 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram159_left : Option (Grid 12) := box12134_5_gram159_leftRows.map Grid.ofRows
private theorem box12134_5_gram159_left_eq : splitChild? row12134Orientation.signs box12134_5_gram158_left 0 0 3 10 (-42361172280489) false = box12134_5_gram159_left := by decide +kernel

private def box12134_5_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_left 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram159_right : Option (Grid 12) := box12134_5_gram159_rightRows.map Grid.ofRows
private theorem box12134_5_gram159_right_eq : splitChild? row12134Orientation.signs box12134_5_gram158_left 0 0 3 10 (-42361172280489) true = box12134_5_gram159_right := by decide +kernel

private def box12134_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram159_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_5_gram160_run0 : Option (Grid 12) := box12134_5_gram160_run0Rows.map Grid.ofRows
private theorem box12134_5_gram160_run0_eq : (box12134_5_gram159_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893)) = box12134_5_gram160_run0 := by decide +kernel

private theorem box12134_5_gram160_run : box12134_5_gram159_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893) = box12134_5_gram160_run0 :=
  box12134_5_gram160_run0_eq

def box12134_5_gram160 : Tree 12 := .close 12 0x304143bab3a9b3944310b3a7b7949783403143a987a3a893
private theorem box12134_5_gram160_checked : box12134_5_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram160_run (by decide +kernel)

private def box12134_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram159_right.bind (run row12134Orientation.signs 12 0x304143bab3a7b394a3944310b7949783403143a943a787a3))).map Grid.toRows)
private def box12134_5_gram161_run0 : Option (Grid 12) := box12134_5_gram161_run0Rows.map Grid.ofRows
private theorem box12134_5_gram161_run0_eq : (box12134_5_gram159_right.bind (run row12134Orientation.signs 12 0x304143bab3a7b394a3944310b7949783403143a943a787a3)) = box12134_5_gram161_run0 := by decide +kernel

private theorem box12134_5_gram161_run : box12134_5_gram159_right.bind (run row12134Orientation.signs 12 0x304143bab3a7b394a3944310b7949783403143a943a787a3) = box12134_5_gram161_run0 :=
  box12134_5_gram161_run0_eq

def box12134_5_gram161 : Tree 12 := .close 12 0x304143bab3a7b394a3944310b7949783403143a943a787a3
private theorem box12134_5_gram161_checked : box12134_5_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram159_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram161_run (by decide +kernel)

def box12134_5_gram159 : Tree 12 := .split 0 0x0 3 10 (-42361172280489) box12134_5_gram160 box12134_5_gram161
private theorem box12134_5_gram159_checked : box12134_5_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram158_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram159_run box12134_5_gram159_left_eq box12134_5_gram159_right_eq box12134_5_gram160_checked box12134_5_gram161_checked

private theorem box12134_5_gram162_run : box12134_5_gram158_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram158_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram158_right

private def box12134_5_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_right 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram162_left : Option (Grid 12) := box12134_5_gram162_leftRows.map Grid.ofRows
private theorem box12134_5_gram162_left_eq : splitChild? row12134Orientation.signs box12134_5_gram158_right 0 0 3 10 (-42361172280489) false = box12134_5_gram162_left := by decide +kernel

private def box12134_5_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram158_right 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram162_right : Option (Grid 12) := box12134_5_gram162_rightRows.map Grid.ofRows
private theorem box12134_5_gram162_right_eq : splitChild? row12134Orientation.signs box12134_5_gram158_right 0 0 3 10 (-42361172280489) true = box12134_5_gram162_right := by decide +kernel

private def box12134_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram162_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_5_gram163_run0 : Option (Grid 12) := box12134_5_gram163_run0Rows.map Grid.ofRows
private theorem box12134_5_gram163_run0_eq : (box12134_5_gram162_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_5_gram163_run0 := by decide +kernel

private theorem box12134_5_gram163_run : box12134_5_gram162_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_5_gram163_run0 :=
  box12134_5_gram163_run0_eq

private def box12134_5_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram163_run0 0 0 9 10 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram163_left : Option (Grid 12) := box12134_5_gram163_leftRows.map Grid.ofRows
private theorem box12134_5_gram163_left_eq : splitChild? row12134Orientation.signs box12134_5_gram163_run0 0 0 9 10 (89116408366095) false = box12134_5_gram163_left := by decide +kernel

private def box12134_5_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram163_run0 0 0 9 10 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram163_right : Option (Grid 12) := box12134_5_gram163_rightRows.map Grid.ofRows
private theorem box12134_5_gram163_right_eq : splitChild? row12134Orientation.signs box12134_5_gram163_run0 0 0 9 10 (89116408366095) true = box12134_5_gram163_right := by decide +kernel

private def box12134_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram163_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3))).map Grid.toRows)
private def box12134_5_gram164_run0 : Option (Grid 12) := box12134_5_gram164_run0Rows.map Grid.ofRows
private theorem box12134_5_gram164_run0_eq : (box12134_5_gram163_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3)) = box12134_5_gram164_run0 := by decide +kernel

private theorem box12134_5_gram164_run : box12134_5_gram163_left.bind (run row12134Orientation.signs 9 0x304143bab3a9b394b4a943a9b3a7b79497a3) = box12134_5_gram164_run0 :=
  box12134_5_gram164_run0_eq

def box12134_5_gram164 : Tree 12 := .close 9 0x304143bab3a9b394b4a943a9b3a7b79497a3
private theorem box12134_5_gram164_checked : box12134_5_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram163_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram164_run (by decide +kernel)

private def box12134_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram163_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_5_gram165_run0 : Option (Grid 12) := box12134_5_gram165_run0Rows.map Grid.ofRows
private theorem box12134_5_gram165_run0_eq : (box12134_5_gram163_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_5_gram165_run0 := by decide +kernel

private theorem box12134_5_gram165_run : box12134_5_gram163_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_5_gram165_run0 :=
  box12134_5_gram165_run0_eq

def box12134_5_gram165 : Tree 12 := .close 2 0x304143a9
private theorem box12134_5_gram165_checked : box12134_5_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram163_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram165_run (by decide +kernel)

def box12134_5_gram163 : Tree 12 := .split 3 0x978387a3a893 9 10 (89116408366095) box12134_5_gram164 box12134_5_gram165
private theorem box12134_5_gram163_checked : box12134_5_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram162_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram163_run box12134_5_gram163_left_eq box12134_5_gram163_right_eq box12134_5_gram164_checked box12134_5_gram165_checked

private def box12134_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram162_right.bind (run row12134Orientation.signs 9 0x93a44310403143a943919174978397a387a3))).map Grid.toRows)
private def box12134_5_gram166_run0 : Option (Grid 12) := box12134_5_gram166_run0Rows.map Grid.ofRows
private theorem box12134_5_gram166_run0_eq : (box12134_5_gram162_right.bind (run row12134Orientation.signs 9 0x93a44310403143a943919174978397a387a3)) = box12134_5_gram166_run0 := by decide +kernel

private theorem box12134_5_gram166_run : box12134_5_gram162_right.bind (run row12134Orientation.signs 9 0x93a44310403143a943919174978397a387a3) = box12134_5_gram166_run0 :=
  box12134_5_gram166_run0_eq

def box12134_5_gram166 : Tree 12 := .close 9 0x93a44310403143a943919174978397a387a3
private theorem box12134_5_gram166_checked : box12134_5_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram162_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram166_run (by decide +kernel)

def box12134_5_gram162 : Tree 12 := .split 0 0x0 3 10 (-42361172280489) box12134_5_gram163 box12134_5_gram166
private theorem box12134_5_gram162_checked : box12134_5_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram158_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram162_run box12134_5_gram162_left_eq box12134_5_gram162_right_eq box12134_5_gram163_checked box12134_5_gram166_checked

def box12134_5_gram158 : Tree 12 := .split 1 0xb4a9 3 9 (135871644451701) box12134_5_gram159 box12134_5_gram162
private theorem box12134_5_gram158_checked : box12134_5_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram156_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram158_run box12134_5_gram158_left_eq box12134_5_gram158_right_eq box12134_5_gram159_checked box12134_5_gram162_checked

def box12134_5_gram156 : Tree 12 := .split 0 0x0 9 10 (65738790323292) box12134_5_gram157 box12134_5_gram158
private theorem box12134_5_gram156_checked : box12134_5_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram156_run box12134_5_gram156_left_eq box12134_5_gram156_right_eq box12134_5_gram157_checked box12134_5_gram158_checked

def box12134_5_gram140 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12134_5_gram141 box12134_5_gram156
private theorem box12134_5_gram140_checked : box12134_5_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram140_run box12134_5_gram140_left_eq box12134_5_gram140_right_eq box12134_5_gram141_checked box12134_5_gram156_checked

private theorem box12134_5_gram167_run : box12134_5_gram139_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram139_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram139_right

private def box12134_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12134_5_gram167_left : Option (Grid 12) := box12134_5_gram167_leftRows.map Grid.ofRows
private theorem box12134_5_gram167_left_eq : splitChild? row12134Orientation.signs box12134_5_gram139_right 0 0 3 10 (-65738790323292) false = box12134_5_gram167_left := by decide +kernel

private def box12134_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram139_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12134_5_gram167_right : Option (Grid 12) := box12134_5_gram167_rightRows.map Grid.ofRows
private theorem box12134_5_gram167_right_eq : splitChild? row12134Orientation.signs box12134_5_gram139_right 0 0 3 10 (-65738790323292) true = box12134_5_gram167_right := by decide +kernel

private theorem box12134_5_gram168_run : box12134_5_gram167_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram167_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram167_left

private def box12134_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram167_left 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram168_left : Option (Grid 12) := box12134_5_gram168_leftRows.map Grid.ofRows
private theorem box12134_5_gram168_left_eq : splitChild? row12134Orientation.signs box12134_5_gram167_left 0 0 9 10 (65738790323292) false = box12134_5_gram168_left := by decide +kernel

private def box12134_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram167_left 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram168_right : Option (Grid 12) := box12134_5_gram168_rightRows.map Grid.ofRows
private theorem box12134_5_gram168_right_eq : splitChild? row12134Orientation.signs box12134_5_gram167_left 0 0 9 10 (65738790323292) true = box12134_5_gram168_right := by decide +kernel

private def box12134_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram168_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_5_gram169_run0 : Option (Grid 12) := box12134_5_gram169_run0Rows.map Grid.ofRows
private theorem box12134_5_gram169_run0_eq : (box12134_5_gram168_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_5_gram169_run0 := by decide +kernel

private theorem box12134_5_gram169_run : box12134_5_gram168_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_5_gram169_run0 :=
  box12134_5_gram169_run0_eq

private def box12134_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram169_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram169_left : Option (Grid 12) := box12134_5_gram169_leftRows.map Grid.ofRows
private theorem box12134_5_gram169_left_eq : splitChild? row12134Orientation.signs box12134_5_gram169_run0 0 0 3 9 (182626880537307) false = box12134_5_gram169_left := by decide +kernel

private def box12134_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram169_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram169_right : Option (Grid 12) := box12134_5_gram169_rightRows.map Grid.ofRows
private theorem box12134_5_gram169_right_eq : splitChild? row12134Orientation.signs box12134_5_gram169_run0 0 0 3 9 (182626880537307) true = box12134_5_gram169_right := by decide +kernel

private def box12134_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram169_left.bind (run row12134Orientation.signs 12 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183))).map Grid.toRows)
private def box12134_5_gram170_run0 : Option (Grid 12) := box12134_5_gram170_run0Rows.map Grid.ofRows
private theorem box12134_5_gram170_run0_eq : (box12134_5_gram169_left.bind (run row12134Orientation.signs 12 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183)) = box12134_5_gram170_run0 := by decide +kernel

private theorem box12134_5_gram170_run : box12134_5_gram169_left.bind (run row12134Orientation.signs 12 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183) = box12134_5_gram170_run0 :=
  box12134_5_gram170_run0_eq

private def box12134_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram170_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram170_left : Option (Grid 12) := box12134_5_gram170_leftRows.map Grid.ofRows
private theorem box12134_5_gram170_left_eq : splitChild? row12134Orientation.signs box12134_5_gram170_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram170_left := by decide +kernel

private def box12134_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram170_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram170_right : Option (Grid 12) := box12134_5_gram170_rightRows.map Grid.ofRows
private theorem box12134_5_gram170_right_eq : splitChild? row12134Orientation.signs box12134_5_gram170_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram170_right := by decide +kernel

private def box12134_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram170_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3))).map Grid.toRows)
private def box12134_5_gram171_run0 : Option (Grid 12) := box12134_5_gram171_run0Rows.map Grid.ofRows
private theorem box12134_5_gram171_run0_eq : (box12134_5_gram170_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3)) = box12134_5_gram171_run0 := by decide +kernel

private theorem box12134_5_gram171_run : box12134_5_gram170_left.bind (run row12134Orientation.signs 9 0xa09490a3a073a04390437081403143a987a3) = box12134_5_gram171_run0 :=
  box12134_5_gram171_run0_eq

def box12134_5_gram171 : Tree 12 := .close 9 0xa09490a3a073a04390437081403143a987a3
private theorem box12134_5_gram171_checked : box12134_5_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram171_run (by decide +kernel)

private def box12134_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram170_right.bind (run row12134Orientation.signs 13 0x30a7a094709497a390a39783a073a0437081403143a987a3a893))).map Grid.toRows)
private def box12134_5_gram172_run0 : Option (Grid 12) := box12134_5_gram172_run0Rows.map Grid.ofRows
private theorem box12134_5_gram172_run0_eq : (box12134_5_gram170_right.bind (run row12134Orientation.signs 13 0x30a7a094709497a390a39783a073a0437081403143a987a3a893)) = box12134_5_gram172_run0 := by decide +kernel

private theorem box12134_5_gram172_run : box12134_5_gram170_right.bind (run row12134Orientation.signs 13 0x30a7a094709497a390a39783a073a0437081403143a987a3a893) = box12134_5_gram172_run0 :=
  box12134_5_gram172_run0_eq

def box12134_5_gram172 : Tree 12 := .close 13 0x30a7a094709497a390a39783a073a0437081403143a987a3a893
private theorem box12134_5_gram172_checked : box12134_5_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram172_run (by decide +kernel)

def box12134_5_gram170 : Tree 12 := .split 12 0xa9b4b4a9a9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183 3 10 (-89116408366095) box12134_5_gram171 box12134_5_gram172
private theorem box12134_5_gram170_checked : box12134_5_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram169_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram170_run box12134_5_gram170_left_eq box12134_5_gram170_right_eq box12134_5_gram171_checked box12134_5_gram172_checked

private def box12134_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram169_right.bind (run row12134Orientation.signs 15 0x91a7a194917497838791a9b49174978397418731b4a9a9b4819397839183))).map Grid.toRows)
private def box12134_5_gram173_run0 : Option (Grid 12) := box12134_5_gram173_run0Rows.map Grid.ofRows
private theorem box12134_5_gram173_run0_eq : (box12134_5_gram169_right.bind (run row12134Orientation.signs 15 0x91a7a194917497838791a9b49174978397418731b4a9a9b4819397839183)) = box12134_5_gram173_run0 := by decide +kernel

private theorem box12134_5_gram173_run : box12134_5_gram169_right.bind (run row12134Orientation.signs 15 0x91a7a194917497838791a9b49174978397418731b4a9a9b4819397839183) = box12134_5_gram173_run0 :=
  box12134_5_gram173_run0_eq

def box12134_5_gram173 : Tree 12 := .close 15 0x91a7a194917497838791a9b49174978397418731b4a9a9b4819397839183
private theorem box12134_5_gram173_checked : box12134_5_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram169_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram173_run (by decide +kernel)

def box12134_5_gram169 : Tree 12 := .split 1 0xb4a9 3 9 (182626880537307) box12134_5_gram170 box12134_5_gram173
private theorem box12134_5_gram169_checked : box12134_5_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram168_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram169_run box12134_5_gram169_left_eq box12134_5_gram169_right_eq box12134_5_gram170_checked box12134_5_gram173_checked

private theorem box12134_5_gram174_run : box12134_5_gram168_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram168_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram168_right

private def box12134_5_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram168_right 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram174_left : Option (Grid 12) := box12134_5_gram174_leftRows.map Grid.ofRows
private theorem box12134_5_gram174_left_eq : splitChild? row12134Orientation.signs box12134_5_gram168_right 0 0 3 9 (182626880537307) false = box12134_5_gram174_left := by decide +kernel

private def box12134_5_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram168_right 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram174_right : Option (Grid 12) := box12134_5_gram174_rightRows.map Grid.ofRows
private theorem box12134_5_gram174_right_eq : splitChild? row12134Orientation.signs box12134_5_gram168_right 0 0 3 9 (182626880537307) true = box12134_5_gram174_right := by decide +kernel

private def box12134_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram174_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_5_gram175_run0 : Option (Grid 12) := box12134_5_gram175_run0Rows.map Grid.ofRows
private theorem box12134_5_gram175_run0_eq : (box12134_5_gram174_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_5_gram175_run0 := by decide +kernel

private theorem box12134_5_gram175_run : box12134_5_gram174_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_5_gram175_run0 :=
  box12134_5_gram175_run0_eq

private def box12134_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram175_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box12134_5_gram175_left : Option (Grid 12) := box12134_5_gram175_leftRows.map Grid.ofRows
private theorem box12134_5_gram175_left_eq : splitChild? row12134Orientation.signs box12134_5_gram175_run0 0 0 3 10 (-89116408366095) false = box12134_5_gram175_left := by decide +kernel

private def box12134_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram175_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box12134_5_gram175_right : Option (Grid 12) := box12134_5_gram175_rightRows.map Grid.ofRows
private theorem box12134_5_gram175_right_eq : splitChild? row12134Orientation.signs box12134_5_gram175_run0 0 0 3 10 (-89116408366095) true = box12134_5_gram175_right := by decide +kernel

private def box12134_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram175_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_5_gram176_run0 : Option (Grid 12) := box12134_5_gram176_run0Rows.map Grid.ofRows
private theorem box12134_5_gram176_run0_eq : (box12134_5_gram175_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_5_gram176_run0 := by decide +kernel

private theorem box12134_5_gram176_run : box12134_5_gram175_left.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_5_gram176_run0 :=
  box12134_5_gram176_run0_eq

def box12134_5_gram176 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_5_gram176_checked : box12134_5_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram175_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram176_run (by decide +kernel)

private theorem box12134_5_gram177_run : box12134_5_gram175_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram175_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram175_right

private def box12134_5_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram175_right 0 0 9 10 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram177_left : Option (Grid 12) := box12134_5_gram177_leftRows.map Grid.ofRows
private theorem box12134_5_gram177_left_eq : splitChild? row12134Orientation.signs box12134_5_gram175_right 0 0 9 10 (89116408366095) false = box12134_5_gram177_left := by decide +kernel

private def box12134_5_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram175_right 0 0 9 10 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram177_right : Option (Grid 12) := box12134_5_gram177_rightRows.map Grid.ofRows
private theorem box12134_5_gram177_right_eq : splitChild? row12134Orientation.signs box12134_5_gram175_right 0 0 9 10 (89116408366095) true = box12134_5_gram177_right := by decide +kernel

private def box12134_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram177_left.bind (run row12134Orientation.signs 20 0x30a770a3a093a07370819041403143a9917497a3819397838791439191749783974197a487a3a893))).map Grid.toRows)
private def box12134_5_gram178_run0 : Option (Grid 12) := box12134_5_gram178_run0Rows.map Grid.ofRows
private theorem box12134_5_gram178_run0_eq : (box12134_5_gram177_left.bind (run row12134Orientation.signs 20 0x30a770a3a093a07370819041403143a9917497a3819397838791439191749783974197a487a3a893)) = box12134_5_gram178_run0 := by decide +kernel

private theorem box12134_5_gram178_run : box12134_5_gram177_left.bind (run row12134Orientation.signs 20 0x30a770a3a093a07370819041403143a9917497a3819397838791439191749783974197a487a3a893) = box12134_5_gram178_run0 :=
  box12134_5_gram178_run0_eq

def box12134_5_gram178 : Tree 12 := .close 20 0x30a770a3a093a07370819041403143a9917497a3819397838791439191749783974197a487a3a893
private theorem box12134_5_gram178_checked : box12134_5_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram177_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram178_run (by decide +kernel)

private def box12134_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram177_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893))).map Grid.toRows)
private def box12134_5_gram179_run0 : Option (Grid 12) := box12134_5_gram179_run0Rows.map Grid.ofRows
private theorem box12134_5_gram179_run0_eq : (box12134_5_gram177_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893)) = box12134_5_gram179_run0 := by decide +kernel

private theorem box12134_5_gram179_run : box12134_5_gram177_right.bind (run row12134Orientation.signs 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893) = box12134_5_gram179_run0 :=
  box12134_5_gram179_run0_eq

def box12134_5_gram179 : Tree 12 := .close 18 0xa09490a3a0414031439890a4a073708140818471403184b9b8a9b4a943a9a19487a3a893
private theorem box12134_5_gram179_checked : box12134_5_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram179_run (by decide +kernel)

def box12134_5_gram177 : Tree 12 := .split 0 0x0 9 10 (89116408366095) box12134_5_gram178 box12134_5_gram179
private theorem box12134_5_gram177_checked : box12134_5_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram175_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram177_run box12134_5_gram177_left_eq box12134_5_gram177_right_eq box12134_5_gram178_checked box12134_5_gram179_checked

def box12134_5_gram175 : Tree 12 := .split 2 0x81939183 3 10 (-89116408366095) box12134_5_gram176 box12134_5_gram177
private theorem box12134_5_gram175_checked : box12134_5_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram174_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram175_run box12134_5_gram175_left_eq box12134_5_gram175_right_eq box12134_5_gram176_checked box12134_5_gram177_checked

private def box12134_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram174_right.bind (run row12134Orientation.signs 31 0xa91090a4a094917490a39783a073879170814081849084938193a0934391903140314310a194917490a39783a07370819741873140314398819397839183))).map Grid.toRows)
private def box12134_5_gram180_run0 : Option (Grid 12) := box12134_5_gram180_run0Rows.map Grid.ofRows
private theorem box12134_5_gram180_run0_eq : (box12134_5_gram174_right.bind (run row12134Orientation.signs 31 0xa91090a4a094917490a39783a073879170814081849084938193a0934391903140314310a194917490a39783a07370819741873140314398819397839183)) = box12134_5_gram180_run0 := by decide +kernel

private theorem box12134_5_gram180_run : box12134_5_gram174_right.bind (run row12134Orientation.signs 31 0xa91090a4a094917490a39783a073879170814081849084938193a0934391903140314310a194917490a39783a07370819741873140314398819397839183) = box12134_5_gram180_run0 :=
  box12134_5_gram180_run0_eq

def box12134_5_gram180 : Tree 12 := .close 31 0xa91090a4a094917490a39783a073879170814081849084938193a0934391903140314310a194917490a39783a07370819741873140314398819397839183
private theorem box12134_5_gram180_checked : box12134_5_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram174_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram180_run (by decide +kernel)

def box12134_5_gram174 : Tree 12 := .split 0 0x0 3 9 (182626880537307) box12134_5_gram175 box12134_5_gram180
private theorem box12134_5_gram174_checked : box12134_5_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram174_run box12134_5_gram174_left_eq box12134_5_gram174_right_eq box12134_5_gram175_checked box12134_5_gram180_checked

def box12134_5_gram168 : Tree 12 := .split 0 0x0 9 10 (65738790323292) box12134_5_gram169 box12134_5_gram174
private theorem box12134_5_gram168_checked : box12134_5_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram167_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram168_run box12134_5_gram168_left_eq box12134_5_gram168_right_eq box12134_5_gram169_checked box12134_5_gram174_checked

private theorem box12134_5_gram181_run : box12134_5_gram167_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram167_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram167_right

private def box12134_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram167_right 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram181_left : Option (Grid 12) := box12134_5_gram181_leftRows.map Grid.ofRows
private theorem box12134_5_gram181_left_eq : splitChild? row12134Orientation.signs box12134_5_gram167_right 0 0 9 10 (65738790323292) false = box12134_5_gram181_left := by decide +kernel

private def box12134_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram167_right 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram181_right : Option (Grid 12) := box12134_5_gram181_rightRows.map Grid.ofRows
private theorem box12134_5_gram181_right_eq : splitChild? row12134Orientation.signs box12134_5_gram167_right 0 0 9 10 (65738790323292) true = box12134_5_gram181_right := by decide +kernel

private def box12134_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram181_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_5_gram182_run0 : Option (Grid 12) := box12134_5_gram182_run0Rows.map Grid.ofRows
private theorem box12134_5_gram182_run0_eq : (box12134_5_gram181_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a997a487a3a893)) = box12134_5_gram182_run0 := by decide +kernel

private theorem box12134_5_gram182_run : box12134_5_gram181_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a997a487a3a893) = box12134_5_gram182_run0 :=
  box12134_5_gram182_run0_eq

private def box12134_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram182_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram182_left : Option (Grid 12) := box12134_5_gram182_leftRows.map Grid.ofRows
private theorem box12134_5_gram182_left_eq : splitChild? row12134Orientation.signs box12134_5_gram182_run0 0 0 3 9 (182626880537307) false = box12134_5_gram182_left := by decide +kernel

private def box12134_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram182_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram182_right : Option (Grid 12) := box12134_5_gram182_rightRows.map Grid.ofRows
private theorem box12134_5_gram182_right_eq : splitChild? row12134Orientation.signs box12134_5_gram182_run0 0 0 3 9 (182626880537307) true = box12134_5_gram182_right := by decide +kernel

private def box12134_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram182_left.bind (run row12134Orientation.signs 6 0x304143a9a9b4439191749783))).map Grid.toRows)
private def box12134_5_gram183_run0 : Option (Grid 12) := box12134_5_gram183_run0Rows.map Grid.ofRows
private theorem box12134_5_gram183_run0_eq : (box12134_5_gram182_left.bind (run row12134Orientation.signs 6 0x304143a9a9b4439191749783)) = box12134_5_gram183_run0 := by decide +kernel

private theorem box12134_5_gram183_run : box12134_5_gram182_left.bind (run row12134Orientation.signs 6 0x304143a9a9b4439191749783) = box12134_5_gram183_run0 :=
  box12134_5_gram183_run0_eq

def box12134_5_gram183 : Tree 12 := .close 6 0x304143a9a9b4439191749783
private theorem box12134_5_gram183_checked : box12134_5_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram183_run (by decide +kernel)

private def box12134_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram182_right.bind (run row12134Orientation.signs 11 0x91a7a1949174978387919741a9b49174819397839183))).map Grid.toRows)
private def box12134_5_gram184_run0 : Option (Grid 12) := box12134_5_gram184_run0Rows.map Grid.ofRows
private theorem box12134_5_gram184_run0_eq : (box12134_5_gram182_right.bind (run row12134Orientation.signs 11 0x91a7a1949174978387919741a9b49174819397839183)) = box12134_5_gram184_run0 := by decide +kernel

private theorem box12134_5_gram184_run : box12134_5_gram182_right.bind (run row12134Orientation.signs 11 0x91a7a1949174978387919741a9b49174819397839183) = box12134_5_gram184_run0 :=
  box12134_5_gram184_run0_eq

def box12134_5_gram184 : Tree 12 := .close 11 0x91a7a1949174978387919741a9b49174819397839183
private theorem box12134_5_gram184_checked : box12134_5_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram184_run (by decide +kernel)

def box12134_5_gram182 : Tree 12 := .split 6 0xb4a9a9b4b4a997a487a3a893 3 9 (182626880537307) box12134_5_gram183 box12134_5_gram184
private theorem box12134_5_gram182_checked : box12134_5_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram181_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram182_run box12134_5_gram182_left_eq box12134_5_gram182_right_eq box12134_5_gram183_checked box12134_5_gram184_checked

private def box12134_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_5_gram185_run0 : Option (Grid 12) := box12134_5_gram185_run0Rows.map Grid.ofRows
private theorem box12134_5_gram185_run0_eq : (box12134_5_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_5_gram185_run0 := by decide +kernel

private theorem box12134_5_gram185_run : box12134_5_gram181_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_5_gram185_run0 :=
  box12134_5_gram185_run0_eq

private def box12134_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram185_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram185_left : Option (Grid 12) := box12134_5_gram185_leftRows.map Grid.ofRows
private theorem box12134_5_gram185_left_eq : splitChild? row12134Orientation.signs box12134_5_gram185_run0 0 0 3 9 (182626880537307) false = box12134_5_gram185_left := by decide +kernel

private def box12134_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram185_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram185_right : Option (Grid 12) := box12134_5_gram185_rightRows.map Grid.ofRows
private theorem box12134_5_gram185_right_eq : splitChild? row12134Orientation.signs box12134_5_gram185_run0 0 0 3 9 (182626880537307) true = box12134_5_gram185_right := by decide +kernel

private def box12134_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram185_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_5_gram186_run0 : Option (Grid 12) := box12134_5_gram186_run0Rows.map Grid.ofRows
private theorem box12134_5_gram186_run0_eq : (box12134_5_gram185_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_5_gram186_run0 := by decide +kernel

private theorem box12134_5_gram186_run : box12134_5_gram185_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_5_gram186_run0 :=
  box12134_5_gram186_run0_eq

private def box12134_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram186_run0 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box12134_5_gram186_left : Option (Grid 12) := box12134_5_gram186_leftRows.map Grid.ofRows
private theorem box12134_5_gram186_left_eq : splitChild? row12134Orientation.signs box12134_5_gram186_run0 0 0 3 10 (-42361172280489) false = box12134_5_gram186_left := by decide +kernel

private def box12134_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram186_run0 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box12134_5_gram186_right : Option (Grid 12) := box12134_5_gram186_rightRows.map Grid.ofRows
private theorem box12134_5_gram186_right_eq : splitChild? row12134Orientation.signs box12134_5_gram186_run0 0 0 3 10 (-42361172280489) true = box12134_5_gram186_right := by decide +kernel

private def box12134_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram186_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_5_gram187_run0 : Option (Grid 12) := box12134_5_gram187_run0Rows.map Grid.ofRows
private theorem box12134_5_gram187_run0_eq : (box12134_5_gram186_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_5_gram187_run0 := by decide +kernel

private theorem box12134_5_gram187_run : box12134_5_gram186_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_5_gram187_run0 :=
  box12134_5_gram187_run0_eq

private def box12134_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram187_run0 0 0 9 10 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram187_left : Option (Grid 12) := box12134_5_gram187_leftRows.map Grid.ofRows
private theorem box12134_5_gram187_left_eq : splitChild? row12134Orientation.signs box12134_5_gram187_run0 0 0 9 10 (89116408366095) false = box12134_5_gram187_left := by decide +kernel

private def box12134_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram187_run0 0 0 9 10 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram187_right : Option (Grid 12) := box12134_5_gram187_rightRows.map Grid.ofRows
private theorem box12134_5_gram187_right_eq : splitChild? row12134Orientation.signs box12134_5_gram187_run0 0 0 9 10 (89116408366095) true = box12134_5_gram187_right := by decide +kernel

private def box12134_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram187_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_5_gram188_run0 : Option (Grid 12) := box12134_5_gram188_run0Rows.map Grid.ofRows
private theorem box12134_5_gram188_run0_eq : (box12134_5_gram187_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_5_gram188_run0 := by decide +kernel

private theorem box12134_5_gram188_run : box12134_5_gram187_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_5_gram188_run0 :=
  box12134_5_gram188_run0_eq

def box12134_5_gram188 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_5_gram188_checked : box12134_5_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram187_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram188_run (by decide +kernel)

private def box12134_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram187_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819031403143a9819343919174974197a3))).map Grid.toRows)
private def box12134_5_gram189_run0 : Option (Grid 12) := box12134_5_gram189_run0Rows.map Grid.ofRows
private theorem box12134_5_gram189_run0_eq : (box12134_5_gram187_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819031403143a9819343919174974197a3)) = box12134_5_gram189_run0 := by decide +kernel

private theorem box12134_5_gram189_run : box12134_5_gram187_right.bind (run row12134Orientation.signs 14 0x431040a9a09490a3a07370819031403143a9819343919174974197a3) = box12134_5_gram189_run0 :=
  box12134_5_gram189_run0_eq

def box12134_5_gram189 : Tree 12 := .close 14 0x431040a9a09490a3a07370819031403143a9819343919174974197a3
private theorem box12134_5_gram189_checked : box12134_5_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram187_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram189_run (by decide +kernel)

def box12134_5_gram187 : Tree 12 := .split 3 0x978387a3a893 9 10 (89116408366095) box12134_5_gram188 box12134_5_gram189
private theorem box12134_5_gram187_checked : box12134_5_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram187_run box12134_5_gram187_left_eq box12134_5_gram187_right_eq box12134_5_gram188_checked box12134_5_gram189_checked

private def box12134_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram186_right.bind (run row12134Orientation.signs 16 0xa394a9434310403143a943914310917497834081403184b9b8a943a787a3a893))).map Grid.toRows)
private def box12134_5_gram190_run0 : Option (Grid 12) := box12134_5_gram190_run0Rows.map Grid.ofRows
private theorem box12134_5_gram190_run0_eq : (box12134_5_gram186_right.bind (run row12134Orientation.signs 16 0xa394a9434310403143a943914310917497834081403184b9b8a943a787a3a893)) = box12134_5_gram190_run0 := by decide +kernel

private theorem box12134_5_gram190_run : box12134_5_gram186_right.bind (run row12134Orientation.signs 16 0xa394a9434310403143a943914310917497834081403184b9b8a943a787a3a893) = box12134_5_gram190_run0 :=
  box12134_5_gram190_run0_eq

def box12134_5_gram190 : Tree 12 := .close 16 0xa394a9434310403143a943914310917497834081403184b9b8a943a787a3a893
private theorem box12134_5_gram190_checked : box12134_5_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram186_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram190_run (by decide +kernel)

def box12134_5_gram186 : Tree 12 := .split 2 0x81939183 3 10 (-42361172280489) box12134_5_gram187 box12134_5_gram190
private theorem box12134_5_gram186_checked : box12134_5_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram186_run box12134_5_gram186_left_eq box12134_5_gram186_right_eq box12134_5_gram187_checked box12134_5_gram190_checked

private def box12134_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram185_right.bind (run row12134Orientation.signs 28 0x7043431070939041403143109174978387914391408184909174819397838791903140314310917497839741873140314398819397839183))).map Grid.toRows)
private def box12134_5_gram191_run0 : Option (Grid 12) := box12134_5_gram191_run0Rows.map Grid.ofRows
private theorem box12134_5_gram191_run0_eq : (box12134_5_gram185_right.bind (run row12134Orientation.signs 28 0x7043431070939041403143109174978387914391408184909174819397838791903140314310917497839741873140314398819397839183)) = box12134_5_gram191_run0 := by decide +kernel

private theorem box12134_5_gram191_run : box12134_5_gram185_right.bind (run row12134Orientation.signs 28 0x7043431070939041403143109174978387914391408184909174819397838791903140314310917497839741873140314398819397839183) = box12134_5_gram191_run0 :=
  box12134_5_gram191_run0_eq

def box12134_5_gram191 : Tree 12 := .close 28 0x7043431070939041403143109174978387914391408184909174819397838791903140314310917497839741873140314398819397839183
private theorem box12134_5_gram191_checked : box12134_5_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram191_run (by decide +kernel)

def box12134_5_gram185 : Tree 12 := .split 2 0x84b9b4a9 3 9 (182626880537307) box12134_5_gram186 box12134_5_gram191
private theorem box12134_5_gram185_checked : box12134_5_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram181_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram185_run box12134_5_gram185_left_eq box12134_5_gram185_right_eq box12134_5_gram186_checked box12134_5_gram191_checked

def box12134_5_gram181 : Tree 12 := .split 0 0x0 9 10 (65738790323292) box12134_5_gram182 box12134_5_gram185
private theorem box12134_5_gram181_checked : box12134_5_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram167_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram181_run box12134_5_gram181_left_eq box12134_5_gram181_right_eq box12134_5_gram182_checked box12134_5_gram185_checked

def box12134_5_gram167 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12134_5_gram168 box12134_5_gram181
private theorem box12134_5_gram167_checked : box12134_5_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram139_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram167_run box12134_5_gram167_left_eq box12134_5_gram167_right_eq box12134_5_gram168_checked box12134_5_gram181_checked

def box12134_5_gram139 : Tree 12 := .split 1 0x97a4 3 9 (159249262494504) box12134_5_gram140 box12134_5_gram167
theorem box12134_5_gram139_checked : box12134_5_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram138_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram139_run box12134_5_gram139_left_eq box12134_5_gram139_right_eq box12134_5_gram140_checked box12134_5_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
