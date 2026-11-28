module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram825_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032))).map Grid.toRows)
private def box12112_25_gram826_run0 : Option (Grid 12) := box12112_25_gram826_run0Rows.map Grid.ofRows
private theorem box12112_25_gram826_run0_eq : (box12112_25_gram825_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032)) = box12112_25_gram826_run0 := by decide +kernel

private theorem box12112_25_gram826_run : box12112_25_gram825_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032) = box12112_25_gram826_run0 :=
  box12112_25_gram826_run0_eq

private def box12112_25_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram826_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram826_left : Option (Grid 12) := box12112_25_gram826_leftRows.map Grid.ofRows
private theorem box12112_25_gram826_left_eq : splitChild? row12112Orientation.signs box12112_25_gram826_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram826_left := by decide +kernel

private def box12112_25_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram826_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram826_right : Option (Grid 12) := box12112_25_gram826_rightRows.map Grid.ofRows
private theorem box12112_25_gram826_right_eq : splitChild? row12112Orientation.signs box12112_25_gram826_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram826_right := by decide +kernel

private def box12112_25_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram826_left.bind (run row12112Orientation.signs 3 0xb120b063a285))).map Grid.toRows)
private def box12112_25_gram827_run0 : Option (Grid 12) := box12112_25_gram827_run0Rows.map Grid.ofRows
private theorem box12112_25_gram827_run0_eq : (box12112_25_gram826_left.bind (run row12112Orientation.signs 3 0xb120b063a285)) = box12112_25_gram827_run0 := by decide +kernel

private theorem box12112_25_gram827_run : box12112_25_gram826_left.bind (run row12112Orientation.signs 3 0xb120b063a285) = box12112_25_gram827_run0 :=
  box12112_25_gram827_run0_eq

private def box12112_25_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram827_run0 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram827_left : Option (Grid 12) := box12112_25_gram827_leftRows.map Grid.ofRows
private theorem box12112_25_gram827_left_eq : splitChild? row12112Orientation.signs box12112_25_gram827_run0 0 0 2 3 (65117759929233) false = box12112_25_gram827_left := by decide +kernel

private def box12112_25_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram827_run0 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram827_right : Option (Grid 12) := box12112_25_gram827_rightRows.map Grid.ofRows
private theorem box12112_25_gram827_right_eq : splitChild? row12112Orientation.signs box12112_25_gram827_run0 0 0 2 3 (65117759929233) true = box12112_25_gram827_right := by decide +kernel

private def box12112_25_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram827_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b2639271752172838052513250322130))).map Grid.toRows)
private def box12112_25_gram828_run0 : Option (Grid 12) := box12112_25_gram828_run0Rows.map Grid.ofRows
private theorem box12112_25_gram828_run0_eq : (box12112_25_gram827_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b2639271752172838052513250322130)) = box12112_25_gram828_run0 := by decide +kernel

private theorem box12112_25_gram828_run : box12112_25_gram827_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b2639271752172838052513250322130) = box12112_25_gram828_run0 :=
  box12112_25_gram828_run0_eq

private def box12112_25_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram828_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram828_left : Option (Grid 12) := box12112_25_gram828_leftRows.map Grid.ofRows
private theorem box12112_25_gram828_left_eq : splitChild? row12112Orientation.signs box12112_25_gram828_run0 0 0 3 6 (78717578518465) false = box12112_25_gram828_left := by decide +kernel

private def box12112_25_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram828_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram828_right : Option (Grid 12) := box12112_25_gram828_rightRows.map Grid.ofRows
private theorem box12112_25_gram828_right_eq : splitChild? row12112Orientation.signs box12112_25_gram828_run0 0 0 3 6 (78717578518465) true = box12112_25_gram828_right := by decide +kernel

private theorem box12112_25_gram829_run : box12112_25_gram828_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram828_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram828_left

private def box12112_25_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram828_left 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram829_left : Option (Grid 12) := box12112_25_gram829_leftRows.map Grid.ofRows
private theorem box12112_25_gram829_left_eq : splitChild? row12112Orientation.signs box12112_25_gram828_left 0 0 2 8 (-151885685685653) false = box12112_25_gram829_left := by decide +kernel

private def box12112_25_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram828_left 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram829_right : Option (Grid 12) := box12112_25_gram829_rightRows.map Grid.ofRows
private theorem box12112_25_gram829_right_eq : splitChild? row12112Orientation.signs box12112_25_gram828_left 0 0 2 8 (-151885685685653) true = box12112_25_gram829_right := by decide +kernel

private def box12112_25_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram829_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram830_run0 : Option (Grid 12) := box12112_25_gram830_run0Rows.map Grid.ofRows
private theorem box12112_25_gram830_run0_eq : (box12112_25_gram829_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram830_run0 := by decide +kernel

private theorem box12112_25_gram830_run : box12112_25_gram829_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram830_run0 :=
  box12112_25_gram830_run0_eq

def box12112_25_gram830 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram830_checked : box12112_25_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram829_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram830_run (by decide +kernel)

private def box12112_25_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram829_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285))).map Grid.toRows)
private def box12112_25_gram831_run0 : Option (Grid 12) := box12112_25_gram831_run0Rows.map Grid.ofRows
private theorem box12112_25_gram831_run0_eq : (box12112_25_gram829_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285)) = box12112_25_gram831_run0 := by decide +kernel

private theorem box12112_25_gram831_run : box12112_25_gram829_right.bind (run row12112Orientation.signs 6 0xb372b263b372b263b3727285) = box12112_25_gram831_run0 :=
  box12112_25_gram831_run0_eq

private def box12112_25_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram831_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram831_left : Option (Grid 12) := box12112_25_gram831_leftRows.map Grid.ofRows
private theorem box12112_25_gram831_left_eq : splitChild? row12112Orientation.signs box12112_25_gram831_run0 0 0 2 3 (58787297332874) false = box12112_25_gram831_left := by decide +kernel

private def box12112_25_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram831_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram831_right : Option (Grid 12) := box12112_25_gram831_rightRows.map Grid.ofRows
private theorem box12112_25_gram831_right_eq : splitChild? row12112Orientation.signs box12112_25_gram831_run0 0 0 2 3 (58787297332874) true = box12112_25_gram831_right := by decide +kernel

private def box12112_25_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram831_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram832_run0 : Option (Grid 12) := box12112_25_gram832_run0Rows.map Grid.ofRows
private theorem box12112_25_gram832_run0_eq : (box12112_25_gram831_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130)) = box12112_25_gram832_run0 := by decide +kernel

private theorem box12112_25_gram832_run : box12112_25_gram831_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b36291626532b132613251322130) = box12112_25_gram832_run0 :=
  box12112_25_gram832_run0_eq

def box12112_25_gram832 : Tree 12 := .close 11 0xb1a5a194b5635382b36291626532b132613251322130
private theorem box12112_25_gram832_checked : box12112_25_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram831_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram832_run (by decide +kernel)

private def box12112_25_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram831_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_25_gram833_run0 : Option (Grid 12) := box12112_25_gram833_run0Rows.map Grid.ofRows
private theorem box12112_25_gram833_run0_eq : (box12112_25_gram831_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_25_gram833_run0 := by decide +kernel

private theorem box12112_25_gram833_run : box12112_25_gram831_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_25_gram833_run0 :=
  box12112_25_gram833_run0_eq

def box12112_25_gram833 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_25_gram833_checked : box12112_25_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram831_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram833_run (by decide +kernel)

def box12112_25_gram831 : Tree 12 := .split 6 0xb372b263b372b263b3727285 2 3 (58787297332874) box12112_25_gram832 box12112_25_gram833
private theorem box12112_25_gram831_checked : box12112_25_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram829_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram831_run box12112_25_gram831_left_eq box12112_25_gram831_right_eq box12112_25_gram832_checked box12112_25_gram833_checked

def box12112_25_gram829 : Tree 12 := .split 0 0x0 2 8 (-151885685685653) box12112_25_gram830 box12112_25_gram831
private theorem box12112_25_gram829_checked : box12112_25_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram828_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram829_run box12112_25_gram829_left_eq box12112_25_gram829_right_eq box12112_25_gram830_checked box12112_25_gram831_checked

private def box12112_25_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram828_right.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b263b06376b2b372b362a3b772857563b26376b2b372b362a7217285a1947563b26376b2b372b36291629062653261326032))).map Grid.toRows)
private def box12112_25_gram834_run0 : Option (Grid 12) := box12112_25_gram834_run0Rows.map Grid.ofRows
private theorem box12112_25_gram834_run0_eq : (box12112_25_gram828_right.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b263b06376b2b372b362a3b772857563b26376b2b372b362a7217285a1947563b26376b2b372b36291629062653261326032)) = box12112_25_gram834_run0 := by decide +kernel

private def box12112_25_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram834_run0.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b3627285))).map Grid.toRows)
private def box12112_25_gram834_run32 : Option (Grid 12) := box12112_25_gram834_run32Rows.map Grid.ofRows
private theorem box12112_25_gram834_run32_eq : (box12112_25_gram834_run0.bind (run row12112Orientation.signs 32 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b3627285)) = box12112_25_gram834_run32 := by decide +kernel

private def box12112_25_gram834_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram834_run32.bind (run row12112Orientation.signs 4 0xb194b4a3a3b2b432))).map Grid.toRows)
private def box12112_25_gram834_run64 : Option (Grid 12) := box12112_25_gram834_run64Rows.map Grid.ofRows
private theorem box12112_25_gram834_run64_eq : (box12112_25_gram834_run32.bind (run row12112Orientation.signs 4 0xb194b4a3a3b2b432)) = box12112_25_gram834_run64 := by decide +kernel

private theorem box12112_25_gram834_run : box12112_25_gram828_right.bind (run row12112Orientation.signs 68 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b263b06376b2b372b362a3b772857563b26376b2b372b362a7217285a1947563b26376b2b372b36291629062653261326032) = box12112_25_gram834_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b263b06376b2b372b362a3b772857563b26376b2b372b362a7217285a1947563b26376b2b372b36291629062653261326032 box12112_25_gram834_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b3627285 box12112_25_gram834_run32_eq (box12112_25_gram834_run64_eq))

def box12112_25_gram834 : Tree 12 := .close 68 0xb194b4a3a3b2b432b132a3214321b980421042a5a365a6b3a2b3a253a6b2b0324391a321a2b3a253a321a253a321a3b8b873b3729362a152a2b8a8b5b873b563b263b372b36272857563b26376b2b372b36272857563b263b06376b2b372b362a3b772857563b26376b2b372b362a7217285a1947563b26376b2b372b36291629062653261326032
private theorem box12112_25_gram834_checked : box12112_25_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram834_run (by decide +kernel)

def box12112_25_gram828 : Tree 12 := .split 15 0xb263b372b263b372b263b3727285b2639271752172838052513250322130 3 6 (78717578518465) box12112_25_gram829 box12112_25_gram834
private theorem box12112_25_gram828_checked : box12112_25_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram828_run box12112_25_gram828_left_eq box12112_25_gram828_right_eq box12112_25_gram829_checked box12112_25_gram834_checked

private def box12112_25_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram827_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram835_run0 : Option (Grid 12) := box12112_25_gram835_run0Rows.map Grid.ofRows
private theorem box12112_25_gram835_run0_eq : (box12112_25_gram827_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram835_run0 := by decide +kernel

private theorem box12112_25_gram835_run : box12112_25_gram827_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram835_run0 :=
  box12112_25_gram835_run0_eq

def box12112_25_gram835 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram835_checked : box12112_25_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram827_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram835_run (by decide +kernel)

def box12112_25_gram827 : Tree 12 := .split 3 0xb120b063a285 2 3 (65117759929233) box12112_25_gram828 box12112_25_gram835
private theorem box12112_25_gram827_checked : box12112_25_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram826_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram827_run box12112_25_gram827_left_eq box12112_25_gram827_right_eq box12112_25_gram828_checked box12112_25_gram835_checked

private theorem box12112_25_gram836_run : box12112_25_gram826_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram826_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram826_right

private def box12112_25_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram826_right 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram836_left : Option (Grid 12) := box12112_25_gram836_leftRows.map Grid.ofRows
private theorem box12112_25_gram836_left_eq : splitChild? row12112Orientation.signs box12112_25_gram826_right 0 0 2 3 (65117759929233) false = box12112_25_gram836_left := by decide +kernel

private def box12112_25_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram826_right 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram836_right : Option (Grid 12) := box12112_25_gram836_rightRows.map Grid.ofRows
private theorem box12112_25_gram836_right_eq : splitChild? row12112Orientation.signs box12112_25_gram826_right 0 0 2 3 (65117759929233) true = box12112_25_gram836_right := by decide +kernel

private def box12112_25_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram836_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b162653251322130))).map Grid.toRows)
private def box12112_25_gram837_run0 : Option (Grid 12) := box12112_25_gram837_run0Rows.map Grid.ofRows
private theorem box12112_25_gram837_run0_eq : (box12112_25_gram836_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b162653251322130)) = box12112_25_gram837_run0 := by decide +kernel

private theorem box12112_25_gram837_run : box12112_25_gram836_left.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b162653251322130) = box12112_25_gram837_run0 :=
  box12112_25_gram837_run0_eq

private def box12112_25_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram837_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram837_left : Option (Grid 12) := box12112_25_gram837_leftRows.map Grid.ofRows
private theorem box12112_25_gram837_left_eq : splitChild? row12112Orientation.signs box12112_25_gram837_run0 0 0 3 6 (78717578518465) false = box12112_25_gram837_left := by decide +kernel

private def box12112_25_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram837_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram837_right : Option (Grid 12) := box12112_25_gram837_rightRows.map Grid.ofRows
private theorem box12112_25_gram837_right_eq : splitChild? row12112Orientation.signs box12112_25_gram837_run0 0 0 3 6 (78717578518465) true = box12112_25_gram837_right := by decide +kernel

private def box12112_25_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram837_left.bind (run row12112Orientation.signs 18 0xb263b372b36272857563b2637263b372b3627285a19476837563b2637263916265326132))).map Grid.toRows)
private def box12112_25_gram838_run0 : Option (Grid 12) := box12112_25_gram838_run0Rows.map Grid.ofRows
private theorem box12112_25_gram838_run0_eq : (box12112_25_gram837_left.bind (run row12112Orientation.signs 18 0xb263b372b36272857563b2637263b372b3627285a19476837563b2637263916265326132)) = box12112_25_gram838_run0 := by decide +kernel

private theorem box12112_25_gram838_run : box12112_25_gram837_left.bind (run row12112Orientation.signs 18 0xb263b372b36272857563b2637263b372b3627285a19476837563b2637263916265326132) = box12112_25_gram838_run0 :=
  box12112_25_gram838_run0_eq

private def box12112_25_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram838_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram838_left : Option (Grid 12) := box12112_25_gram838_leftRows.map Grid.ofRows
private theorem box12112_25_gram838_left_eq : splitChild? row12112Orientation.signs box12112_25_gram838_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram838_left := by decide +kernel

private def box12112_25_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram838_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram838_right : Option (Grid 12) := box12112_25_gram838_rightRows.map Grid.ofRows
private theorem box12112_25_gram838_right_eq : splitChild? row12112Orientation.signs box12112_25_gram838_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram838_right := by decide +kernel

private def box12112_25_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram838_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b362713272857283b263b372))).map Grid.toRows)
private def box12112_25_gram839_run0 : Option (Grid 12) := box12112_25_gram839_run0Rows.map Grid.ofRows
private theorem box12112_25_gram839_run0_eq : (box12112_25_gram838_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b362713272857283b263b372)) = box12112_25_gram839_run0 := by decide +kernel

private theorem box12112_25_gram839_run : box12112_25_gram838_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b362713272857283b263b372) = box12112_25_gram839_run0 :=
  box12112_25_gram839_run0_eq

private def box12112_25_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram839_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram839_left : Option (Grid 12) := box12112_25_gram839_leftRows.map Grid.ofRows
private theorem box12112_25_gram839_left_eq : splitChild? row12112Orientation.signs box12112_25_gram839_run0 0 0 2 3 (58787297332874) false = box12112_25_gram839_left := by decide +kernel

private def box12112_25_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram839_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram839_right : Option (Grid 12) := box12112_25_gram839_rightRows.map Grid.ofRows
private theorem box12112_25_gram839_right_eq : splitChild? row12112Orientation.signs box12112_25_gram839_run0 0 0 2 3 (58787297332874) true = box12112_25_gram839_right := by decide +kernel

private def box12112_25_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram839_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563b372b36291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram840_run0 : Option (Grid 12) := box12112_25_gram840_run0Rows.map Grid.ofRows
private theorem box12112_25_gram840_run0_eq : (box12112_25_gram839_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563b372b36291626532b132613251322130)) = box12112_25_gram840_run0 := by decide +kernel

private theorem box12112_25_gram840_run : box12112_25_gram839_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563b372b36291626532b132613251322130) = box12112_25_gram840_run0 :=
  box12112_25_gram840_run0_eq

def box12112_25_gram840 : Tree 12 := .close 11 0xb1a5a194b563b372b36291626532b132613251322130
private theorem box12112_25_gram840_checked : box12112_25_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram839_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram840_run (by decide +kernel)

private def box12112_25_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram839_right.bind (run row12112Orientation.signs 20 0x514254b142b14251b52151ba5496b1a5a194b563b2639582b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_25_gram841_run0 : Option (Grid 12) := box12112_25_gram841_run0Rows.map Grid.ofRows
private theorem box12112_25_gram841_run0_eq : (box12112_25_gram839_right.bind (run row12112Orientation.signs 20 0x514254b142b14251b52151ba5496b1a5a194b563b2639582b36291626532b1326132513292712130)) = box12112_25_gram841_run0 := by decide +kernel

private theorem box12112_25_gram841_run : box12112_25_gram839_right.bind (run row12112Orientation.signs 20 0x514254b142b14251b52151ba5496b1a5a194b563b2639582b36291626532b1326132513292712130) = box12112_25_gram841_run0 :=
  box12112_25_gram841_run0_eq

def box12112_25_gram841 : Tree 12 := .close 20 0x514254b142b14251b52151ba5496b1a5a194b563b2639582b36291626532b1326132513292712130
private theorem box12112_25_gram841_checked : box12112_25_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram839_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram841_run (by decide +kernel)

def box12112_25_gram839 : Tree 12 := .split 10 0xb263b372b263b372b362713272857283b263b372 2 3 (58787297332874) box12112_25_gram840 box12112_25_gram841
private theorem box12112_25_gram839_checked : box12112_25_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram838_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram839_run box12112_25_gram839_left_eq box12112_25_gram839_right_eq box12112_25_gram840_checked box12112_25_gram841_checked

private def box12112_25_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram838_right.bind (run row12112Orientation.signs 29 0x532151ba53865186b1a5b563b372b362a1528632b1328132a2b8a8b5b8738673b563b263b372b3628152b8327632653251327283b2635382b372))).map Grid.toRows)
private def box12112_25_gram842_run0 : Option (Grid 12) := box12112_25_gram842_run0Rows.map Grid.ofRows
private theorem box12112_25_gram842_run0_eq : (box12112_25_gram838_right.bind (run row12112Orientation.signs 29 0x532151ba53865186b1a5b563b372b362a1528632b1328132a2b8a8b5b8738673b563b263b372b3628152b8327632653251327283b2635382b372)) = box12112_25_gram842_run0 := by decide +kernel

private theorem box12112_25_gram842_run : box12112_25_gram838_right.bind (run row12112Orientation.signs 29 0x532151ba53865186b1a5b563b372b362a1528632b1328132a2b8a8b5b8738673b563b263b372b3628152b8327632653251327283b2635382b372) = box12112_25_gram842_run0 :=
  box12112_25_gram842_run0_eq

def box12112_25_gram842 : Tree 12 := .close 29 0x532151ba53865186b1a5b563b372b362a1528632b1328132a2b8a8b5b8738673b563b263b372b3628152b8327632653251327283b2635382b372
private theorem box12112_25_gram842_checked : box12112_25_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram838_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram842_run (by decide +kernel)

def box12112_25_gram838 : Tree 12 := .split 18 0xb263b372b36272857563b2637263b372b3627285a19476837563b2637263916265326132 2 8 (-129203739988457) box12112_25_gram839 box12112_25_gram842
private theorem box12112_25_gram838_checked : box12112_25_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram837_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram838_run box12112_25_gram838_left_eq box12112_25_gram838_right_eq box12112_25_gram839_checked box12112_25_gram842_checked

private def box12112_25_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram837_right.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980a2b8a8b5728572b3b873b5637563b263b063b372b362936271324391927190717285a19476837563b26372637063b372b36293629162b0629062653261326032))).map Grid.toRows)
private def box12112_25_gram843_run0 : Option (Grid 12) := box12112_25_gram843_run0Rows.map Grid.ofRows
private theorem box12112_25_gram843_run0_eq : (box12112_25_gram837_right.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980a2b8a8b5728572b3b873b5637563b263b063b372b362936271324391927190717285a19476837563b26372637063b372b36293629162b0629062653261326032)) = box12112_25_gram843_run0 := by decide +kernel

private def box12112_25_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram843_run0.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980))).map Grid.toRows)
private def box12112_25_gram843_run32 : Option (Grid 12) := box12112_25_gram843_run32Rows.map Grid.ofRows
private theorem box12112_25_gram843_run32_eq : (box12112_25_gram843_run0.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980)) = box12112_25_gram843_run32 := by decide +kernel

private def box12112_25_gram843_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram843_run32.bind (run row12112Orientation.signs 17 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5))).map Grid.toRows)
private def box12112_25_gram843_run64 : Option (Grid 12) := box12112_25_gram843_run64Rows.map Grid.ofRows
private theorem box12112_25_gram843_run64_eq : (box12112_25_gram843_run32.bind (run row12112Orientation.signs 17 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5)) = box12112_25_gram843_run64 := by decide +kernel

private theorem box12112_25_gram843_run : box12112_25_gram837_right.bind (run row12112Orientation.signs 81 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980a2b8a8b5728572b3b873b5637563b263b063b372b362936271324391927190717285a19476837563b26372637063b372b36293629162b0629062653261326032) = box12112_25_gram843_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980a2b8a8b5728572b3b873b5637563b263b063b372b362936271324391927190717285a19476837563b26372637063b372b36293629162b0629062653261326032 box12112_25_gram843_run0_eq (run_from_eq row12112Orientation.signs 32 17 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980 box12112_25_gram843_run32_eq (box12112_25_gram843_run64_eq))

def box12112_25_gram843 : Tree 12 := .close 81 0x2173214343b271b2b372b142b43242b142a1a2514251b4314321421054ba51ba42a5b1a5b563b263b372b362a152b432b1324391425140315321421051baa2b893b6a8b572b3b873b563b263b372b172b3629362a152b1327132439192714031b980a2b8a8b5728572b3b873b5637563b263b063b372b362936271324391927190717285a19476837563b26372637063b372b36293629162b0629062653261326032
private theorem box12112_25_gram843_checked : box12112_25_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram837_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram843_run (by decide +kernel)

def box12112_25_gram837 : Tree 12 := .split 18 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b162653251322130 3 6 (78717578518465) box12112_25_gram838 box12112_25_gram843
private theorem box12112_25_gram837_checked : box12112_25_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram836_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram837_run box12112_25_gram837_left_eq box12112_25_gram837_right_eq box12112_25_gram838_checked box12112_25_gram843_checked

private def box12112_25_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram836_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130))).map Grid.toRows)
private def box12112_25_gram844_run0 : Option (Grid 12) := box12112_25_gram844_run0Rows.map Grid.ofRows
private theorem box12112_25_gram844_run0_eq : (box12112_25_gram836_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130)) = box12112_25_gram844_run0 := by decide +kernel

private theorem box12112_25_gram844_run : box12112_25_gram836_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130) = box12112_25_gram844_run0 :=
  box12112_25_gram844_run0_eq

private def box12112_25_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram844_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram844_left : Option (Grid 12) := box12112_25_gram844_leftRows.map Grid.ofRows
private theorem box12112_25_gram844_left_eq : splitChild? row12112Orientation.signs box12112_25_gram844_run0 0 0 3 6 (78717578518465) false = box12112_25_gram844_left := by decide +kernel

private def box12112_25_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram844_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram844_right : Option (Grid 12) := box12112_25_gram844_rightRows.map Grid.ofRows
private theorem box12112_25_gram844_right_eq : splitChild? row12112Orientation.signs box12112_25_gram844_run0 0 0 3 6 (78717578518465) true = box12112_25_gram844_right := by decide +kernel

private def box12112_25_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram844_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_25_gram845_run0 : Option (Grid 12) := box12112_25_gram845_run0Rows.map Grid.ofRows
private theorem box12112_25_gram845_run0_eq : (box12112_25_gram844_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_25_gram845_run0 := by decide +kernel

private theorem box12112_25_gram845_run : box12112_25_gram844_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_25_gram845_run0 :=
  box12112_25_gram845_run0_eq

private def box12112_25_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram845_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram845_left : Option (Grid 12) := box12112_25_gram845_leftRows.map Grid.ofRows
private theorem box12112_25_gram845_left_eq : splitChild? row12112Orientation.signs box12112_25_gram845_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram845_left := by decide +kernel

private def box12112_25_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram845_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram845_right : Option (Grid 12) := box12112_25_gram845_rightRows.map Grid.ofRows
private theorem box12112_25_gram845_right_eq : splitChild? row12112Orientation.signs box12112_25_gram845_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram845_right := by decide +kernel

private def box12112_25_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram845_left.bind (run row12112Orientation.signs 12 0xb372b263b3724391b263b37293629271728575217283b263))).map Grid.toRows)
private def box12112_25_gram846_run0 : Option (Grid 12) := box12112_25_gram846_run0Rows.map Grid.ofRows
private theorem box12112_25_gram846_run0_eq : (box12112_25_gram845_left.bind (run row12112Orientation.signs 12 0xb372b263b3724391b263b37293629271728575217283b263)) = box12112_25_gram846_run0 := by decide +kernel

private theorem box12112_25_gram846_run : box12112_25_gram845_left.bind (run row12112Orientation.signs 12 0xb372b263b3724391b263b37293629271728575217283b263) = box12112_25_gram846_run0 :=
  box12112_25_gram846_run0_eq

private def box12112_25_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram846_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram846_left : Option (Grid 12) := box12112_25_gram846_leftRows.map Grid.ofRows
private theorem box12112_25_gram846_left_eq : splitChild? row12112Orientation.signs box12112_25_gram846_run0 0 0 2 3 (71448222525592) false = box12112_25_gram846_left := by decide +kernel

private def box12112_25_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram846_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram846_right : Option (Grid 12) := box12112_25_gram846_rightRows.map Grid.ofRows
private theorem box12112_25_gram846_right_eq : splitChild? row12112Orientation.signs box12112_25_gram846_run0 0 0 2 3 (71448222525592) true = box12112_25_gram846_right := by decide +kernel

private def box12112_25_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram846_left.bind (run row12112Orientation.signs 19 0xb1a4a152b432b132a2b143214210b1a5a194b563b2634253538291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram847_run0 : Option (Grid 12) := box12112_25_gram847_run0Rows.map Grid.ofRows
private theorem box12112_25_gram847_run0_eq : (box12112_25_gram846_left.bind (run row12112Orientation.signs 19 0xb1a4a152b432b132a2b143214210b1a5a194b563b2634253538291626532b132613251322130)) = box12112_25_gram847_run0 := by decide +kernel

private theorem box12112_25_gram847_run : box12112_25_gram846_left.bind (run row12112Orientation.signs 19 0xb1a4a152b432b132a2b143214210b1a5a194b563b2634253538291626532b132613251322130) = box12112_25_gram847_run0 :=
  box12112_25_gram847_run0_eq

def box12112_25_gram847 : Tree 12 := .close 19 0xb1a4a152b432b132a2b143214210b1a5a194b563b2634253538291626532b132613251322130
private theorem box12112_25_gram847_checked : box12112_25_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram847_run (by decide +kernel)

private def box12112_25_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram846_right.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214210b1a5a19491837183b563b2634253b382538251826532b132813251322130))).map Grid.toRows)
private def box12112_25_gram848_run0 : Option (Grid 12) := box12112_25_gram848_run0Rows.map Grid.ofRows
private theorem box12112_25_gram848_run0_eq : (box12112_25_gram846_right.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214210b1a5a19491837183b563b2634253b382538251826532b132813251322130)) = box12112_25_gram848_run0 := by decide +kernel

private theorem box12112_25_gram848_run : box12112_25_gram846_right.bind (run row12112Orientation.signs 22 0xb1a4b172a152b432a2b143214210b1a5a19491837183b563b2634253b382538251826532b132813251322130) = box12112_25_gram848_run0 :=
  box12112_25_gram848_run0_eq

def box12112_25_gram848 : Tree 12 := .close 22 0xb1a4b172a152b432a2b143214210b1a5a19491837183b563b2634253b382538251826532b132813251322130
private theorem box12112_25_gram848_checked : box12112_25_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram846_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram848_run (by decide +kernel)

def box12112_25_gram846 : Tree 12 := .split 12 0xb372b263b3724391b263b37293629271728575217283b263 2 3 (71448222525592) box12112_25_gram847 box12112_25_gram848
private theorem box12112_25_gram846_checked : box12112_25_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram845_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram846_run box12112_25_gram846_left_eq box12112_25_gram846_right_eq box12112_25_gram847_checked box12112_25_gram848_checked

private def box12112_25_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram845_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132))).map Grid.toRows)
private def box12112_25_gram849_run0 : Option (Grid 12) := box12112_25_gram849_run0Rows.map Grid.ofRows
private theorem box12112_25_gram849_run0_eq : (box12112_25_gram845_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132)) = box12112_25_gram849_run0 := by decide +kernel

private theorem box12112_25_gram849_run : box12112_25_gram845_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132) = box12112_25_gram849_run0 :=
  box12112_25_gram849_run0_eq

private def box12112_25_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram849_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram849_left : Option (Grid 12) := box12112_25_gram849_leftRows.map Grid.ofRows
private theorem box12112_25_gram849_left_eq : splitChild? row12112Orientation.signs box12112_25_gram849_run0 0 0 2 3 (71448222525592) false = box12112_25_gram849_left := by decide +kernel

private def box12112_25_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram849_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram849_right : Option (Grid 12) := box12112_25_gram849_rightRows.map Grid.ofRows
private theorem box12112_25_gram849_right_eq : splitChild? row12112Orientation.signs box12112_25_gram849_run0 0 0 2 3 (71448222525592) true = box12112_25_gram849_right := by decide +kernel

private def box12112_25_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram849_left.bind (run row12112Orientation.signs 28 0x51bab1a4a194b563a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b132613251322130))).map Grid.toRows)
private def box12112_25_gram850_run0 : Option (Grid 12) := box12112_25_gram850_run0Rows.map Grid.ofRows
private theorem box12112_25_gram850_run0_eq : (box12112_25_gram849_left.bind (run row12112Orientation.signs 28 0x51bab1a4a194b563a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b132613251322130)) = box12112_25_gram850_run0 := by decide +kernel

private theorem box12112_25_gram850_run : box12112_25_gram849_left.bind (run row12112Orientation.signs 28 0x51bab1a4a194b563a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b132613251322130) = box12112_25_gram850_run0 :=
  box12112_25_gram850_run0_eq

def box12112_25_gram850 : Tree 12 := .close 28 0x51bab1a4a194b563a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b132613251322130
private theorem box12112_25_gram850_checked : box12112_25_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram849_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram850_run (by decide +kernel)

private def box12112_25_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram849_right.bind (run row12112Orientation.signs 32 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1645143514251a32154baa3b67285b563b263b372b172b4325461a251a3417521432142107285a19472837183b2634253b3729162815265326132513275212130))).map Grid.toRows)
private def box12112_25_gram851_run0 : Option (Grid 12) := box12112_25_gram851_run0Rows.map Grid.ofRows
private theorem box12112_25_gram851_run0_eq : (box12112_25_gram849_right.bind (run row12112Orientation.signs 32 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1645143514251a32154baa3b67285b563b263b372b172b4325461a251a3417521432142107285a19472837183b2634253b3729162815265326132513275212130)) = box12112_25_gram851_run0 := by decide +kernel

private def box12112_25_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram851_run0.bind (run row12112Orientation.signs 13 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1))).map Grid.toRows)
private def box12112_25_gram851_run32 : Option (Grid 12) := box12112_25_gram851_run32Rows.map Grid.ofRows
private theorem box12112_25_gram851_run32_eq : (box12112_25_gram851_run0.bind (run row12112Orientation.signs 13 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1)) = box12112_25_gram851_run32 := by decide +kernel

private theorem box12112_25_gram851_run : box12112_25_gram849_right.bind (run row12112Orientation.signs 45 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1645143514251a32154baa3b67285b563b263b372b172b4325461a251a3417521432142107285a19472837183b2634253b3729162815265326132513275212130) = box12112_25_gram851_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1645143514251a32154baa3b67285b563b263b372b172b4325461a251a3417521432142107285a19472837183b2634253b3729162815265326132513275212130 box12112_25_gram851_run0_eq (box12112_25_gram851_run32_eq)

def box12112_25_gram851 : Tree 12 := .close 45 0xb1a4a194a964b16491646154b463a653b372a142a632b432a2b1645143514251a32154baa3b67285b563b263b372b172b4325461a251a3417521432142107285a19472837183b2634253b3729162815265326132513275212130
private theorem box12112_25_gram851_checked : box12112_25_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram849_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram851_run (by decide +kernel)

def box12112_25_gram849 : Tree 12 := .split 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132 2 3 (71448222525592) box12112_25_gram850 box12112_25_gram851
private theorem box12112_25_gram849_checked : box12112_25_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram845_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram849_run box12112_25_gram849_left_eq box12112_25_gram849_right_eq box12112_25_gram850_checked box12112_25_gram851_checked

def box12112_25_gram845 : Tree 12 := .split 2 0x91626132 2 8 (-129203739988457) box12112_25_gram846 box12112_25_gram849
private theorem box12112_25_gram845_checked : box12112_25_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram844_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram845_run box12112_25_gram845_left_eq box12112_25_gram845_right_eq box12112_25_gram846_checked box12112_25_gram849_checked

private def box12112_25_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram844_right.bind (run row12112Orientation.signs 5 0x7563a194768391626132))).map Grid.toRows)
private def box12112_25_gram852_run0 : Option (Grid 12) := box12112_25_gram852_run0Rows.map Grid.ofRows
private theorem box12112_25_gram852_run0_eq : (box12112_25_gram844_right.bind (run row12112Orientation.signs 5 0x7563a194768391626132)) = box12112_25_gram852_run0 := by decide +kernel

private theorem box12112_25_gram852_run : box12112_25_gram844_right.bind (run row12112Orientation.signs 5 0x7563a194768391626132) = box12112_25_gram852_run0 :=
  box12112_25_gram852_run0_eq

private def box12112_25_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram852_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram852_left : Option (Grid 12) := box12112_25_gram852_leftRows.map Grid.ofRows
private theorem box12112_25_gram852_left_eq : splitChild? row12112Orientation.signs box12112_25_gram852_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram852_left := by decide +kernel

private def box12112_25_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram852_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram852_right : Option (Grid 12) := box12112_25_gram852_rightRows.map Grid.ofRows
private theorem box12112_25_gram852_right_eq : splitChild? row12112Orientation.signs box12112_25_gram852_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram852_right := by decide +kernel

private def box12112_25_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram852_left.bind (run row12112Orientation.signs 24 0xb132b263b372b172b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857283b263))).map Grid.toRows)
private def box12112_25_gram853_run0 : Option (Grid 12) := box12112_25_gram853_run0Rows.map Grid.ofRows
private theorem box12112_25_gram853_run0_eq : (box12112_25_gram852_left.bind (run row12112Orientation.signs 24 0xb132b263b372b172b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857283b263)) = box12112_25_gram853_run0 := by decide +kernel

private theorem box12112_25_gram853_run : box12112_25_gram852_left.bind (run row12112Orientation.signs 24 0xb132b263b372b172b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857283b263) = box12112_25_gram853_run0 :=
  box12112_25_gram853_run0_eq

private def box12112_25_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram853_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram853_left : Option (Grid 12) := box12112_25_gram853_leftRows.map Grid.ofRows
private theorem box12112_25_gram853_left_eq : splitChild? row12112Orientation.signs box12112_25_gram853_run0 0 0 2 3 (71448222525592) false = box12112_25_gram853_left := by decide +kernel

private def box12112_25_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram853_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram853_right : Option (Grid 12) := box12112_25_gram853_rightRows.map Grid.ofRows
private theorem box12112_25_gram853_right_eq : splitChild? row12112Orientation.signs box12112_25_gram853_run0 0 0 2 3 (71448222525592) true = box12112_25_gram853_right := by decide +kernel

private def box12112_25_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram853_left.bind (run row12112Orientation.signs 24 0xb142b13242b1b451425154ba51bab1a4a194b563b2635382b372b172b3629162a1526532b43271325132a2b143212130))).map Grid.toRows)
private def box12112_25_gram854_run0 : Option (Grid 12) := box12112_25_gram854_run0Rows.map Grid.ofRows
private theorem box12112_25_gram854_run0_eq : (box12112_25_gram853_left.bind (run row12112Orientation.signs 24 0xb142b13242b1b451425154ba51bab1a4a194b563b2635382b372b172b3629162a1526532b43271325132a2b143212130)) = box12112_25_gram854_run0 := by decide +kernel

private theorem box12112_25_gram854_run : box12112_25_gram853_left.bind (run row12112Orientation.signs 24 0xb142b13242b1b451425154ba51bab1a4a194b563b2635382b372b172b3629162a1526532b43271325132a2b143212130) = box12112_25_gram854_run0 :=
  box12112_25_gram854_run0_eq

def box12112_25_gram854 : Tree 12 := .close 24 0xb142b13242b1b451425154ba51bab1a4a194b563b2635382b372b172b3629162a1526532b43271325132a2b143212130
private theorem box12112_25_gram854_checked : box12112_25_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram853_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram854_run (by decide +kernel)

private def box12112_25_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram853_right.bind (run row12112Orientation.signs 28 0x42b34263425343b2b37243514251b421643054ba51bab1a5a194b563b263425353825182b36291626532b432b13281325132603243212130))).map Grid.toRows)
private def box12112_25_gram855_run0 : Option (Grid 12) := box12112_25_gram855_run0Rows.map Grid.ofRows
private theorem box12112_25_gram855_run0_eq : (box12112_25_gram853_right.bind (run row12112Orientation.signs 28 0x42b34263425343b2b37243514251b421643054ba51bab1a5a194b563b263425353825182b36291626532b432b13281325132603243212130)) = box12112_25_gram855_run0 := by decide +kernel

private theorem box12112_25_gram855_run : box12112_25_gram853_right.bind (run row12112Orientation.signs 28 0x42b34263425343b2b37243514251b421643054ba51bab1a5a194b563b263425353825182b36291626532b432b13281325132603243212130) = box12112_25_gram855_run0 :=
  box12112_25_gram855_run0_eq

def box12112_25_gram855 : Tree 12 := .close 28 0x42b34263425343b2b37243514251b421643054ba51bab1a5a194b563b263425353825182b36291626532b432b13281325132603243212130
private theorem box12112_25_gram855_checked : box12112_25_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram853_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram855_run (by decide +kernel)

def box12112_25_gram853 : Tree 12 := .split 24 0xb132b263b372b172b362b263b372b3624210b263b372b3624031b263b372b3624391b263b3729362927172857283b263 2 3 (71448222525592) box12112_25_gram854 box12112_25_gram855
private theorem box12112_25_gram853_checked : box12112_25_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram852_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram853_run box12112_25_gram853_left_eq box12112_25_gram853_right_eq box12112_25_gram854_checked box12112_25_gram855_checked

private def box12112_25_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram852_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263))).map Grid.toRows)
private def box12112_25_gram856_run0 : Option (Grid 12) := box12112_25_gram856_run0Rows.map Grid.ofRows
private theorem box12112_25_gram856_run0_eq : (box12112_25_gram852_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263)) = box12112_25_gram856_run0 := by decide +kernel

private theorem box12112_25_gram856_run : box12112_25_gram852_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263) = box12112_25_gram856_run0 :=
  box12112_25_gram856_run0_eq

private def box12112_25_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram856_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram856_left : Option (Grid 12) := box12112_25_gram856_leftRows.map Grid.ofRows
private theorem box12112_25_gram856_left_eq : splitChild? row12112Orientation.signs box12112_25_gram856_run0 0 0 2 3 (71448222525592) false = box12112_25_gram856_left := by decide +kernel

private def box12112_25_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram856_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram856_right : Option (Grid 12) := box12112_25_gram856_rightRows.map Grid.ofRows
private theorem box12112_25_gram856_right_eq : splitChild? row12112Orientation.signs box12112_25_gram856_run0 0 0 2 3 (71448222525592) true = box12112_25_gram856_right := by decide +kernel

private def box12112_25_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram856_left.bind (run row12112Orientation.signs 14 0xb1a4a152b432b132a2b1b1a5b563b263b3726532b132513243212130))).map Grid.toRows)
private def box12112_25_gram857_run0 : Option (Grid 12) := box12112_25_gram857_run0Rows.map Grid.ofRows
private theorem box12112_25_gram857_run0_eq : (box12112_25_gram856_left.bind (run row12112Orientation.signs 14 0xb1a4a152b432b132a2b1b1a5b563b263b3726532b132513243212130)) = box12112_25_gram857_run0 := by decide +kernel

private theorem box12112_25_gram857_run : box12112_25_gram856_left.bind (run row12112Orientation.signs 14 0xb1a4a152b432b132a2b1b1a5b563b263b3726532b132513243212130) = box12112_25_gram857_run0 :=
  box12112_25_gram857_run0_eq

def box12112_25_gram857 : Tree 12 := .close 14 0xb1a4a152b432b132a2b1b1a5b563b263b3726532b132513243212130
private theorem box12112_25_gram857_checked : box12112_25_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram856_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram857_run (by decide +kernel)

private def box12112_25_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram856_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263916281526532b432b13281326132513243212130))).map Grid.toRows)
private def box12112_25_gram858_run0 : Option (Grid 12) := box12112_25_gram858_run0Rows.map Grid.ofRows
private theorem box12112_25_gram858_run0_eq : (box12112_25_gram856_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263916281526532b432b13281326132513243212130)) = box12112_25_gram858_run0 := by decide +kernel

private def box12112_25_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram858_run0.bind (run row12112Orientation.signs 2 0xb4214296))).map Grid.toRows)
private def box12112_25_gram858_run32 : Option (Grid 12) := box12112_25_gram858_run32Rows.map Grid.ofRows
private theorem box12112_25_gram858_run32_eq : (box12112_25_gram858_run0.bind (run row12112Orientation.signs 2 0xb4214296)) = box12112_25_gram858_run32 := by decide +kernel

private theorem box12112_25_gram858_run : box12112_25_gram856_right.bind (run row12112Orientation.signs 34 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263916281526532b432b13281326132513243212130) = box12112_25_gram858_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263916281526532b432b13281326132513243212130 box12112_25_gram858_run0_eq (box12112_25_gram858_run32_eq)

def box12112_25_gram858 : Tree 12 := .close 34 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263916281526532b432b13281326132513243212130
private theorem box12112_25_gram858_checked : box12112_25_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram856_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram858_run (by decide +kernel)

def box12112_25_gram856 : Tree 12 := .split 17 0xb263b372b3624210b263b372b3624031b263b3724391b263b372936292717285b263 2 3 (71448222525592) box12112_25_gram857 box12112_25_gram858
private theorem box12112_25_gram856_checked : box12112_25_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram852_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram856_run box12112_25_gram856_left_eq box12112_25_gram856_right_eq box12112_25_gram857_checked box12112_25_gram858_checked

def box12112_25_gram852 : Tree 12 := .split 5 0x7563a194768391626132 2 8 (-129203739988457) box12112_25_gram853 box12112_25_gram856
private theorem box12112_25_gram852_checked : box12112_25_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram844_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram852_run box12112_25_gram852_left_eq box12112_25_gram852_right_eq box12112_25_gram853_checked box12112_25_gram856_checked

def box12112_25_gram844 : Tree 12 := .split 8 0x92717521b1607283b063425351322130 3 6 (78717578518465) box12112_25_gram845 box12112_25_gram852
private theorem box12112_25_gram844_checked : box12112_25_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram836_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram844_run box12112_25_gram844_left_eq box12112_25_gram844_right_eq box12112_25_gram845_checked box12112_25_gram852_checked

def box12112_25_gram836 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram837 box12112_25_gram844
private theorem box12112_25_gram836_checked : box12112_25_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram826_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram836_run box12112_25_gram836_left_eq box12112_25_gram836_right_eq box12112_25_gram837_checked box12112_25_gram844_checked

def box12112_25_gram826 : Tree 12 := .split 6 0x768350635162653261326032 2 8 (-140544712837055) box12112_25_gram827 box12112_25_gram836
theorem box12112_25_gram826_checked : box12112_25_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram825_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram826_run box12112_25_gram826_left_eq box12112_25_gram826_right_eq box12112_25_gram827_checked box12112_25_gram836_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
