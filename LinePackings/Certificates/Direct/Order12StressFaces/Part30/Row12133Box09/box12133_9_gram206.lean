module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram168_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_9_gram206_run0 : Option (Grid 12) := box12133_9_gram206_run0Rows.map Grid.ofRows
private theorem box12133_9_gram206_run0_eq : (box12133_9_gram168_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_9_gram206_run0 := by decide +kernel

private theorem box12133_9_gram206_run : box12133_9_gram168_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_9_gram206_run0 :=
  box12133_9_gram206_run0_eq

private def box12133_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram206_run0 0 0 4 8 (65426714899990) false).map Grid.toRows)
private def box12133_9_gram206_left : Option (Grid 12) := box12133_9_gram206_leftRows.map Grid.ofRows
private theorem box12133_9_gram206_left_eq : splitChild? row12133Orientation.signs box12133_9_gram206_run0 0 0 4 8 (65426714899990) false = box12133_9_gram206_left := by decide +kernel

private def box12133_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram206_run0 0 0 4 8 (65426714899990) true).map Grid.toRows)
private def box12133_9_gram206_right : Option (Grid 12) := box12133_9_gram206_rightRows.map Grid.ofRows
private theorem box12133_9_gram206_right_eq : splitChild? row12133Orientation.signs box12133_9_gram206_run0 0 0 4 8 (65426714899990) true = box12133_9_gram206_right := by decide +kernel

private def box12133_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram206_left.bind (run row12133Orientation.signs 25 0x51a454b8b5805183b031803140315398b198b38493814381814343818143438181434381b18481434381b498918481434381))).map Grid.toRows)
private def box12133_9_gram207_run0 : Option (Grid 12) := box12133_9_gram207_run0Rows.map Grid.ofRows
private theorem box12133_9_gram207_run0_eq : (box12133_9_gram206_left.bind (run row12133Orientation.signs 25 0x51a454b8b5805183b031803140315398b198b38493814381814343818143438181434381b18481434381b498918481434381)) = box12133_9_gram207_run0 := by decide +kernel

private theorem box12133_9_gram207_run : box12133_9_gram206_left.bind (run row12133Orientation.signs 25 0x51a454b8b5805183b031803140315398b198b38493814381814343818143438181434381b18481434381b498918481434381) = box12133_9_gram207_run0 :=
  box12133_9_gram207_run0_eq

private def box12133_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram207_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram207_left : Option (Grid 12) := box12133_9_gram207_leftRows.map Grid.ofRows
private theorem box12133_9_gram207_left_eq : splitChild? row12133Orientation.signs box12133_9_gram207_run0 0 0 1 10 (92379220116636) false = box12133_9_gram207_left := by decide +kernel

private def box12133_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram207_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram207_right : Option (Grid 12) := box12133_9_gram207_rightRows.map Grid.ofRows
private theorem box12133_9_gram207_right_eq : splitChild? row12133Orientation.signs box12133_9_gram207_run0 0 0 1 10 (92379220116636) true = box12133_9_gram207_right := by decide +kernel

private theorem box12133_9_gram208_run : box12133_9_gram207_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram207_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram207_left

private def box12133_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram207_left 0 0 4 8 (48173580333486) false).map Grid.toRows)
private def box12133_9_gram208_left : Option (Grid 12) := box12133_9_gram208_leftRows.map Grid.ofRows
private theorem box12133_9_gram208_left_eq : splitChild? row12133Orientation.signs box12133_9_gram207_left 0 0 4 8 (48173580333486) false = box12133_9_gram208_left := by decide +kernel

private def box12133_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram207_left 0 0 4 8 (48173580333486) true).map Grid.toRows)
private def box12133_9_gram208_right : Option (Grid 12) := box12133_9_gram208_rightRows.map Grid.ofRows
private theorem box12133_9_gram208_right_eq : splitChild? row12133Orientation.signs box12133_9_gram207_left 0 0 4 8 (48173580333486) true = box12133_9_gram208_right := by decide +kernel

private def box12133_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram208_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_9_gram209_run0 : Option (Grid 12) := box12133_9_gram209_run0Rows.map Grid.ofRows
private theorem box12133_9_gram209_run0_eq : (box12133_9_gram208_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_9_gram209_run0 := by decide +kernel

private theorem box12133_9_gram209_run : box12133_9_gram208_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_9_gram209_run0 :=
  box12133_9_gram209_run0_eq

def box12133_9_gram209 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_9_gram209_checked : box12133_9_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram209_run (by decide +kernel)

private def box12133_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram208_right.bind (run row12133Orientation.signs 25 0x51945184915454a151a954b851a45183b5a1ba41a941b58054b8b4985398b198ba859384b1849184b0848143ba814381a841))).map Grid.toRows)
private def box12133_9_gram210_run0 : Option (Grid 12) := box12133_9_gram210_run0Rows.map Grid.ofRows
private theorem box12133_9_gram210_run0_eq : (box12133_9_gram208_right.bind (run row12133Orientation.signs 25 0x51945184915454a151a954b851a45183b5a1ba41a941b58054b8b4985398b198ba859384b1849184b0848143ba814381a841)) = box12133_9_gram210_run0 := by decide +kernel

private theorem box12133_9_gram210_run : box12133_9_gram208_right.bind (run row12133Orientation.signs 25 0x51945184915454a151a954b851a45183b5a1ba41a941b58054b8b4985398b198ba859384b1849184b0848143ba814381a841) = box12133_9_gram210_run0 :=
  box12133_9_gram210_run0_eq

def box12133_9_gram210 : Tree 12 := .close 25 0x51945184915454a151a954b851a45183b5a1ba41a941b58054b8b4985398b198ba859384b1849184b0848143ba814381a841
private theorem box12133_9_gram210_checked : box12133_9_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram210_run (by decide +kernel)

def box12133_9_gram208 : Tree 12 := .split 0 0x0 4 8 (48173580333486) box12133_9_gram209 box12133_9_gram210
private theorem box12133_9_gram208_checked : box12133_9_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram208_run box12133_9_gram208_left_eq box12133_9_gram208_right_eq box12133_9_gram209_checked box12133_9_gram210_checked

private def box12133_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram207_right.bind (run row12133Orientation.signs 7 0x805151a951a454b8b58151a4a941))).map Grid.toRows)
private def box12133_9_gram211_run0 : Option (Grid 12) := box12133_9_gram211_run0Rows.map Grid.ofRows
private theorem box12133_9_gram211_run0_eq : (box12133_9_gram207_right.bind (run row12133Orientation.signs 7 0x805151a951a454b8b58151a4a941)) = box12133_9_gram211_run0 := by decide +kernel

private theorem box12133_9_gram211_run : box12133_9_gram207_right.bind (run row12133Orientation.signs 7 0x805151a951a454b8b58151a4a941) = box12133_9_gram211_run0 :=
  box12133_9_gram211_run0_eq

def box12133_9_gram211 : Tree 12 := .close 7 0x805151a951a454b8b58151a4a941
private theorem box12133_9_gram211_checked : box12133_9_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram207_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram211_run (by decide +kernel)

def box12133_9_gram207 : Tree 12 := .split 25 0x51a454b8b5805183b031803140315398b198b38493814381814343818143438181434381b18481434381b498918481434381 1 10 (92379220116636) box12133_9_gram208 box12133_9_gram211
private theorem box12133_9_gram207_checked : box12133_9_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram206_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram207_run box12133_9_gram207_left_eq box12133_9_gram207_right_eq box12133_9_gram208_checked box12133_9_gram211_checked

private def box12133_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram206_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_9_gram212_run0 : Option (Grid 12) := box12133_9_gram212_run0Rows.map Grid.ofRows
private theorem box12133_9_gram212_run0_eq : (box12133_9_gram206_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_9_gram212_run0 := by decide +kernel

private theorem box12133_9_gram212_run : box12133_9_gram206_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_9_gram212_run0 :=
  box12133_9_gram212_run0_eq

private def box12133_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram212_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram212_left : Option (Grid 12) := box12133_9_gram212_leftRows.map Grid.ofRows
private theorem box12133_9_gram212_left_eq : splitChild? row12133Orientation.signs box12133_9_gram212_run0 0 0 1 10 (92379220116636) false = box12133_9_gram212_left := by decide +kernel

private def box12133_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram212_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram212_right : Option (Grid 12) := box12133_9_gram212_rightRows.map Grid.ofRows
private theorem box12133_9_gram212_right_eq : splitChild? row12133Orientation.signs box12133_9_gram212_run0 0 0 1 10 (92379220116636) true = box12133_9_gram212_right := by decide +kernel

private theorem box12133_9_gram213_run : box12133_9_gram212_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram212_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram212_left

private def box12133_9_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram212_left 0 0 1 8 (184993823925872) false).map Grid.toRows)
private def box12133_9_gram213_left : Option (Grid 12) := box12133_9_gram213_leftRows.map Grid.ofRows
private theorem box12133_9_gram213_left_eq : splitChild? row12133Orientation.signs box12133_9_gram212_left 0 0 1 8 (184993823925872) false = box12133_9_gram213_left := by decide +kernel

private def box12133_9_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram212_left 0 0 1 8 (184993823925872) true).map Grid.toRows)
private def box12133_9_gram213_right : Option (Grid 12) := box12133_9_gram213_rightRows.map Grid.ofRows
private theorem box12133_9_gram213_right_eq : splitChild? row12133Orientation.signs box12133_9_gram212_left 0 0 1 8 (184993823925872) true = box12133_9_gram213_right := by decide +kernel

private def box12133_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram213_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031))).map Grid.toRows)
private def box12133_9_gram214_run0 : Option (Grid 12) := box12133_9_gram214_run0Rows.map Grid.ofRows
private theorem box12133_9_gram214_run0_eq : (box12133_9_gram213_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031)) = box12133_9_gram214_run0 := by decide +kernel

private theorem box12133_9_gram214_run : box12133_9_gram213_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031) = box12133_9_gram214_run0 :=
  box12133_9_gram214_run0_eq

private def box12133_9_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram214_run0 0 0 4 8 (82679849466494) false).map Grid.toRows)
private def box12133_9_gram214_left : Option (Grid 12) := box12133_9_gram214_leftRows.map Grid.ofRows
private theorem box12133_9_gram214_left_eq : splitChild? row12133Orientation.signs box12133_9_gram214_run0 0 0 4 8 (82679849466494) false = box12133_9_gram214_left := by decide +kernel

private def box12133_9_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram214_run0 0 0 4 8 (82679849466494) true).map Grid.toRows)
private def box12133_9_gram214_right : Option (Grid 12) := box12133_9_gram214_rightRows.map Grid.ofRows
private theorem box12133_9_gram214_right_eq : splitChild? row12133Orientation.signs box12133_9_gram214_run0 0 0 4 8 (82679849466494) true = box12133_9_gram214_right := by decide +kernel

private def box12133_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram214_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b4b1a451a45183ba4154b85398ba85b5a4b1a4ba4154b8b498b198ba859384b18491844381a841))).map Grid.toRows)
private def box12133_9_gram215_run0 : Option (Grid 12) := box12133_9_gram215_run0Rows.map Grid.ofRows
private theorem box12133_9_gram215_run0_eq : (box12133_9_gram214_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b4b1a451a45183ba4154b85398ba85b5a4b1a4ba4154b8b498b198ba859384b18491844381a841)) = box12133_9_gram215_run0 := by decide +kernel

private theorem box12133_9_gram215_run : box12133_9_gram214_left.bind (run row12133Orientation.signs 22 0xb1a5ba85a8b4b1a451a45183ba4154b85398ba85b5a4b1a4ba4154b8b498b198ba859384b18491844381a841) = box12133_9_gram215_run0 :=
  box12133_9_gram215_run0_eq

def box12133_9_gram215 : Tree 12 := .close 22 0xb1a5ba85a8b4b1a451a45183ba4154b85398ba85b5a4b1a4ba4154b8b498b198ba859384b18491844381a841
private theorem box12133_9_gram215_checked : box12133_9_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram214_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram215_run (by decide +kernel)

private def box12133_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram214_right.bind (run row12133Orientation.signs 20 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b08443814081a841))).map Grid.toRows)
private def box12133_9_gram216_run0 : Option (Grid 12) := box12133_9_gram216_run0Rows.map Grid.ofRows
private theorem box12133_9_gram216_run0_eq : (box12133_9_gram214_right.bind (run row12133Orientation.signs 20 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b08443814081a841)) = box12133_9_gram216_run0 := by decide +kernel

private theorem box12133_9_gram216_run : box12133_9_gram214_right.bind (run row12133Orientation.signs 20 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b08443814081a841) = box12133_9_gram216_run0 :=
  box12133_9_gram216_run0_eq

def box12133_9_gram216 : Tree 12 := .close 20 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b580b4985398b198ba8593849184b08443814081a841
private theorem box12133_9_gram216_checked : box12133_9_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram214_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram216_run (by decide +kernel)

def box12133_9_gram214 : Tree 12 := .split 6 0xb580b084ba844081a8418031 4 8 (82679849466494) box12133_9_gram215 box12133_9_gram216
private theorem box12133_9_gram214_checked : box12133_9_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram213_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram214_run box12133_9_gram214_left_eq box12133_9_gram214_right_eq box12133_9_gram215_checked box12133_9_gram216_checked

private def box12133_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram213_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1ba8551a454b8b580b043ba414031ba94b38443b1a941b1985198b38491844381a8418031))).map Grid.toRows)
private def box12133_9_gram217_run0 : Option (Grid 12) := box12133_9_gram217_run0Rows.map Grid.ofRows
private theorem box12133_9_gram217_run0_eq : (box12133_9_gram213_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1ba8551a454b8b580b043ba414031ba94b38443b1a941b1985198b38491844381a8418031)) = box12133_9_gram217_run0 := by decide +kernel

private theorem box12133_9_gram217_run : box12133_9_gram213_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1ba8551a454b8b580b043ba414031ba94b38443b1a941b1985198b38491844381a8418031) = box12133_9_gram217_run0 :=
  box12133_9_gram217_run0_eq

def box12133_9_gram217 : Tree 12 := .close 22 0x108551a454b8b5a1ba8551a454b8b580b043ba414031ba94b38443b1a941b1985198b38491844381a8418031
private theorem box12133_9_gram217_checked : box12133_9_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram213_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram217_run (by decide +kernel)

def box12133_9_gram213 : Tree 12 := .split 0 0x0 1 8 (184993823925872) box12133_9_gram214 box12133_9_gram217
private theorem box12133_9_gram213_checked : box12133_9_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram212_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram213_run box12133_9_gram213_left_eq box12133_9_gram213_right_eq box12133_9_gram214_checked box12133_9_gram217_checked

private def box12133_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram212_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_9_gram218_run0 : Option (Grid 12) := box12133_9_gram218_run0Rows.map Grid.ofRows
private theorem box12133_9_gram218_run0_eq : (box12133_9_gram212_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_9_gram218_run0 := by decide +kernel

private theorem box12133_9_gram218_run : box12133_9_gram212_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_9_gram218_run0 :=
  box12133_9_gram218_run0_eq

private def box12133_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram218_run0 0 0 1 8 (184993823925872) false).map Grid.toRows)
private def box12133_9_gram218_left : Option (Grid 12) := box12133_9_gram218_leftRows.map Grid.ofRows
private theorem box12133_9_gram218_left_eq : splitChild? row12133Orientation.signs box12133_9_gram218_run0 0 0 1 8 (184993823925872) false = box12133_9_gram218_left := by decide +kernel

private def box12133_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram218_run0 0 0 1 8 (184993823925872) true).map Grid.toRows)
private def box12133_9_gram218_right : Option (Grid 12) := box12133_9_gram218_rightRows.map Grid.ofRows
private theorem box12133_9_gram218_right_eq : splitChild? row12133Orientation.signs box12133_9_gram218_run0 0 0 1 8 (184993823925872) true = box12133_9_gram218_right := by decide +kernel

private def box12133_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram218_left.bind (run row12133Orientation.signs 32 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8b1a451a4b5a1ba4154b8ba85b1a451a4b58054b8ba85b031b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031))).map Grid.toRows)
private def box12133_9_gram219_run0 : Option (Grid 12) := box12133_9_gram219_run0Rows.map Grid.ofRows
private theorem box12133_9_gram219_run0_eq : (box12133_9_gram218_left.bind (run row12133Orientation.signs 32 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8b1a451a4b5a1ba4154b8ba85b1a451a4b58054b8ba85b031b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031)) = box12133_9_gram219_run0 := by decide +kernel

private def box12133_9_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram219_run0.bind (run row12133Orientation.signs 13 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8))).map Grid.toRows)
private def box12133_9_gram219_run32 : Option (Grid 12) := box12133_9_gram219_run32Rows.map Grid.ofRows
private theorem box12133_9_gram219_run32_eq : (box12133_9_gram219_run0.bind (run row12133Orientation.signs 13 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8)) = box12133_9_gram219_run32 := by decide +kernel

private theorem box12133_9_gram219_run : box12133_9_gram218_left.bind (run row12133Orientation.signs 45 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8b1a451a4b5a1ba4154b8ba85b1a451a4b58054b8ba85b031b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031) = box12133_9_gram219_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8b1a451a4b5a1ba4154b8ba85b1a451a4b58054b8ba85b031b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031 box12133_9_gram219_run0_eq (box12133_9_gram219_run32_eq)

def box12133_9_gram219 : Tree 12 := .close 45 0xa951a94151a991b851b8b1a5ba85a9b451a4a8b1b5a1ba4154b8b1a451a4b5a1ba4154b8ba85b1a451a4b58054b8ba85b031b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031
private theorem box12133_9_gram219_checked : box12133_9_gram219.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram218_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram219_run (by decide +kernel)

private def box12133_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram218_right.bind (run row12133Orientation.signs 22 0xa951a941519891a451a4a95154b851a4b58054b8b0434031b580b04343b14031b1985198b384918443818031))).map Grid.toRows)
private def box12133_9_gram220_run0 : Option (Grid 12) := box12133_9_gram220_run0Rows.map Grid.ofRows
private theorem box12133_9_gram220_run0_eq : (box12133_9_gram218_right.bind (run row12133Orientation.signs 22 0xa951a941519891a451a4a95154b851a4b58054b8b0434031b580b04343b14031b1985198b384918443818031)) = box12133_9_gram220_run0 := by decide +kernel

private theorem box12133_9_gram220_run : box12133_9_gram218_right.bind (run row12133Orientation.signs 22 0xa951a941519891a451a4a95154b851a4b58054b8b0434031b580b04343b14031b1985198b384918443818031) = box12133_9_gram220_run0 :=
  box12133_9_gram220_run0_eq

def box12133_9_gram220 : Tree 12 := .close 22 0xa951a941519891a451a4a95154b851a4b58054b8b0434031b580b04343b14031b1985198b384918443818031
private theorem box12133_9_gram220_checked : box12133_9_gram220.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram218_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram220_run (by decide +kernel)

def box12133_9_gram218 : Tree 12 := .split 2 0xba94a941 1 8 (184993823925872) box12133_9_gram219 box12133_9_gram220
private theorem box12133_9_gram218_checked : box12133_9_gram218.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram212_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram218_run box12133_9_gram218_left_eq box12133_9_gram218_right_eq box12133_9_gram219_checked box12133_9_gram220_checked

def box12133_9_gram212 : Tree 12 := .split 2 0xb4989184 1 10 (92379220116636) box12133_9_gram213 box12133_9_gram218
private theorem box12133_9_gram212_checked : box12133_9_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram206_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram212_run box12133_9_gram212_left_eq box12133_9_gram212_right_eq box12133_9_gram213_checked box12133_9_gram218_checked

def box12133_9_gram206 : Tree 12 := .split 1 0x8431 4 8 (65426714899990) box12133_9_gram207 box12133_9_gram212
theorem box12133_9_gram206_checked : box12133_9_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram168_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram206_run box12133_9_gram206_left_eq box12133_9_gram206_right_eq box12133_9_gram207_checked box12133_9_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
