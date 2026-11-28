module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram766_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_21_gram824_run0 : Option (Grid 12) := box12112_21_gram824_run0Rows.map Grid.ofRows
private theorem box12112_21_gram824_run0_eq : (box12112_21_gram766_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_21_gram824_run0 := by decide +kernel

private theorem box12112_21_gram824_run : box12112_21_gram766_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_21_gram824_run0 :=
  box12112_21_gram824_run0_eq

private def box12112_21_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram824_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram824_left : Option (Grid 12) := box12112_21_gram824_leftRows.map Grid.ofRows
private theorem box12112_21_gram824_left_eq : splitChild? row12112Orientation.signs box12112_21_gram824_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram824_left := by decide +kernel

private def box12112_21_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram824_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram824_right : Option (Grid 12) := box12112_21_gram824_rightRows.map Grid.ofRows
private theorem box12112_21_gram824_right_eq : splitChild? row12112Orientation.signs box12112_21_gram824_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram824_right := by decide +kernel

private def box12112_21_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram824_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_21_gram825_run0 : Option (Grid 12) := box12112_21_gram825_run0Rows.map Grid.ofRows
private theorem box12112_21_gram825_run0_eq : (box12112_21_gram824_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_21_gram825_run0 := by decide +kernel

private theorem box12112_21_gram825_run : box12112_21_gram824_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_21_gram825_run0 :=
  box12112_21_gram825_run0_eq

private def box12112_21_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram825_run0 0 0 2 3 (57135100879880) false).map Grid.toRows)
private def box12112_21_gram825_left : Option (Grid 12) := box12112_21_gram825_leftRows.map Grid.ofRows
private theorem box12112_21_gram825_left_eq : splitChild? row12112Orientation.signs box12112_21_gram825_run0 0 0 2 3 (57135100879880) false = box12112_21_gram825_left := by decide +kernel

private def box12112_21_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram825_run0 0 0 2 3 (57135100879880) true).map Grid.toRows)
private def box12112_21_gram825_right : Option (Grid 12) := box12112_21_gram825_rightRows.map Grid.ofRows
private theorem box12112_21_gram825_right_eq : splitChild? row12112Orientation.signs box12112_21_gram825_run0 0 0 2 3 (57135100879880) true = box12112_21_gram825_right := by decide +kernel

private theorem box12112_21_gram826_run : box12112_21_gram825_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram825_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram825_left

private def box12112_21_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram825_left 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram826_left : Option (Grid 12) := box12112_21_gram826_leftRows.map Grid.ofRows
private theorem box12112_21_gram826_left_eq : splitChild? row12112Orientation.signs box12112_21_gram825_left 0 0 3 6 (89197175071735) false = box12112_21_gram826_left := by decide +kernel

private def box12112_21_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram825_left 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram826_right : Option (Grid 12) := box12112_21_gram826_rightRows.map Grid.ofRows
private theorem box12112_21_gram826_right_eq : splitChild? row12112Orientation.signs box12112_21_gram825_left 0 0 3 6 (89197175071735) true = box12112_21_gram826_right := by decide +kernel

private def box12112_21_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram826_left.bind (run row12112Orientation.signs 8 0x80328230328680628652863265326032))).map Grid.toRows)
private def box12112_21_gram827_run0 : Option (Grid 12) := box12112_21_gram827_run0Rows.map Grid.ofRows
private theorem box12112_21_gram827_run0_eq : (box12112_21_gram826_left.bind (run row12112Orientation.signs 8 0x80328230328680628652863265326032)) = box12112_21_gram827_run0 := by decide +kernel

private theorem box12112_21_gram827_run : box12112_21_gram826_left.bind (run row12112Orientation.signs 8 0x80328230328680628652863265326032) = box12112_21_gram827_run0 :=
  box12112_21_gram827_run0_eq

def box12112_21_gram827 : Tree 12 := .close 8 0x80328230328680628652863265326032
private theorem box12112_21_gram827_checked : box12112_21_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram826_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram827_run (by decide +kernel)

private def box12112_21_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram826_right.bind (run row12112Orientation.signs 9 0x32b77283b2637263b36272857563b2636532))).map Grid.toRows)
private def box12112_21_gram828_run0 : Option (Grid 12) := box12112_21_gram828_run0Rows.map Grid.ofRows
private theorem box12112_21_gram828_run0_eq : (box12112_21_gram826_right.bind (run row12112Orientation.signs 9 0x32b77283b2637263b36272857563b2636532)) = box12112_21_gram828_run0 := by decide +kernel

private theorem box12112_21_gram828_run : box12112_21_gram826_right.bind (run row12112Orientation.signs 9 0x32b77283b2637263b36272857563b2636532) = box12112_21_gram828_run0 :=
  box12112_21_gram828_run0_eq

def box12112_21_gram828 : Tree 12 := .close 9 0x32b77283b2637263b36272857563b2636532
private theorem box12112_21_gram828_checked : box12112_21_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram826_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram828_run (by decide +kernel)

def box12112_21_gram826 : Tree 12 := .split 0 0x0 3 6 (89197175071735) box12112_21_gram827 box12112_21_gram828
private theorem box12112_21_gram826_checked : box12112_21_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram825_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram826_run box12112_21_gram826_left_eq box12112_21_gram826_right_eq box12112_21_gram827_checked box12112_21_gram828_checked

private def box12112_21_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram825_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_21_gram829_run0 : Option (Grid 12) := box12112_21_gram829_run0Rows.map Grid.ofRows
private theorem box12112_21_gram829_run0_eq : (box12112_21_gram825_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_21_gram829_run0 := by decide +kernel

private theorem box12112_21_gram829_run : box12112_21_gram825_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_21_gram829_run0 :=
  box12112_21_gram829_run0_eq

private def box12112_21_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram829_run0 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram829_left : Option (Grid 12) := box12112_21_gram829_leftRows.map Grid.ofRows
private theorem box12112_21_gram829_left_eq : splitChild? row12112Orientation.signs box12112_21_gram829_run0 0 0 3 6 (89197175071735) false = box12112_21_gram829_left := by decide +kernel

private def box12112_21_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram829_run0 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram829_right : Option (Grid 12) := box12112_21_gram829_rightRows.map Grid.ofRows
private theorem box12112_21_gram829_right_eq : splitChild? row12112Orientation.signs box12112_21_gram829_run0 0 0 3 6 (89197175071735) true = box12112_21_gram829_right := by decide +kernel

private def box12112_21_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram829_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032))).map Grid.toRows)
private def box12112_21_gram830_run0 : Option (Grid 12) := box12112_21_gram830_run0Rows.map Grid.ofRows
private theorem box12112_21_gram830_run0_eq : (box12112_21_gram829_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032)) = box12112_21_gram830_run0 := by decide +kernel

private theorem box12112_21_gram830_run : box12112_21_gram829_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032) = box12112_21_gram830_run0 :=
  box12112_21_gram830_run0_eq

private def box12112_21_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram830_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram830_left : Option (Grid 12) := box12112_21_gram830_leftRows.map Grid.ofRows
private theorem box12112_21_gram830_left_eq : splitChild? row12112Orientation.signs box12112_21_gram830_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram830_left := by decide +kernel

private def box12112_21_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram830_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram830_right : Option (Grid 12) := box12112_21_gram830_rightRows.map Grid.ofRows
private theorem box12112_21_gram830_right_eq : splitChild? row12112Orientation.signs box12112_21_gram830_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram830_right := by decide +kernel

private def box12112_21_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram830_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_21_gram831_run0 : Option (Grid 12) := box12112_21_gram831_run0Rows.map Grid.ofRows
private theorem box12112_21_gram831_run0_eq : (box12112_21_gram830_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_21_gram831_run0 := by decide +kernel

private theorem box12112_21_gram831_run : box12112_21_gram830_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_21_gram831_run0 :=
  box12112_21_gram831_run0_eq

private def box12112_21_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram831_run0 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram831_left : Option (Grid 12) := box12112_21_gram831_leftRows.map Grid.ofRows
private theorem box12112_21_gram831_left_eq : splitChild? row12112Orientation.signs box12112_21_gram831_run0 0 0 2 3 (73227350223640) false = box12112_21_gram831_left := by decide +kernel

private def box12112_21_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram831_run0 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram831_right : Option (Grid 12) := box12112_21_gram831_rightRows.map Grid.ofRows
private theorem box12112_21_gram831_right_eq : splitChild? row12112Orientation.signs box12112_21_gram831_run0 0 0 2 3 (73227350223640) true = box12112_21_gram831_right := by decide +kernel

private def box12112_21_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram831_left.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b83286a1865186a8b5a685b863b563b26363826182b372b1728632b132813286738173b263b3727632653271325132a1947283b26372635382b1629162613292712130))).map Grid.toRows)
private def box12112_21_gram832_run0 : Option (Grid 12) := box12112_21_gram832_run0Rows.map Grid.ofRows
private theorem box12112_21_gram832_run0_eq : (box12112_21_gram831_left.bind (run row12112Orientation.signs 32 0xb1a2a152a251213051baa2b83286a1865186a8b5a685b863b563b26363826182b372b1728632b132813286738173b263b3727632653271325132a1947283b26372635382b1629162613292712130)) = box12112_21_gram832_run0 := by decide +kernel

private def box12112_21_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram832_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a251213051baa2b83286))).map Grid.toRows)
private def box12112_21_gram832_run32 : Option (Grid 12) := box12112_21_gram832_run32Rows.map Grid.ofRows
private theorem box12112_21_gram832_run32_eq : (box12112_21_gram832_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a251213051baa2b83286)) = box12112_21_gram832_run32 := by decide +kernel

private theorem box12112_21_gram832_run : box12112_21_gram831_left.bind (run row12112Orientation.signs 39 0xb1a2a152a251213051baa2b83286a1865186a8b5a685b863b563b26363826182b372b1728632b132813286738173b263b3727632653271325132a1947283b26372635382b1629162613292712130) = box12112_21_gram832_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a2a152a251213051baa2b83286a1865186a8b5a685b863b563b26363826182b372b1728632b132813286738173b263b3727632653271325132a1947283b26372635382b1629162613292712130 box12112_21_gram832_run0_eq (box12112_21_gram832_run32_eq)

def box12112_21_gram832 : Tree 12 := .close 39 0xb1a2a152a251213051baa2b83286a1865186a8b5a685b863b563b26363826182b372b1728632b132813286738173b263b3727632653271325132a1947283b26372635382b1629162613292712130
private theorem box12112_21_gram832_checked : box12112_21_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram831_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram832_run (by decide +kernel)

private def box12112_21_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram831_right.bind (run row12112Orientation.signs 4 0xb162613292712130))).map Grid.toRows)
private def box12112_21_gram833_run0 : Option (Grid 12) := box12112_21_gram833_run0Rows.map Grid.ofRows
private theorem box12112_21_gram833_run0_eq : (box12112_21_gram831_right.bind (run row12112Orientation.signs 4 0xb162613292712130)) = box12112_21_gram833_run0 := by decide +kernel

private theorem box12112_21_gram833_run : box12112_21_gram831_right.bind (run row12112Orientation.signs 4 0xb162613292712130) = box12112_21_gram833_run0 :=
  box12112_21_gram833_run0_eq

private def box12112_21_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram833_run0 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram833_left : Option (Grid 12) := box12112_21_gram833_leftRows.map Grid.ofRows
private theorem box12112_21_gram833_left_eq : splitChild? row12112Orientation.signs box12112_21_gram833_run0 0 0 3 6 (77331724767431) false = box12112_21_gram833_left := by decide +kernel

private def box12112_21_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram833_run0 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram833_right : Option (Grid 12) := box12112_21_gram833_rightRows.map Grid.ofRows
private theorem box12112_21_gram833_right_eq : splitChild? row12112Orientation.signs box12112_21_gram833_run0 0 0 3 6 (77331724767431) true = box12112_21_gram833_right := by decide +kernel

private def box12112_21_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram833_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391728575637263936292717683b2637263916265326132))).map Grid.toRows)
private def box12112_21_gram834_run0 : Option (Grid 12) := box12112_21_gram834_run0Rows.map Grid.ofRows
private theorem box12112_21_gram834_run0_eq : (box12112_21_gram833_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391728575637263936292717683b2637263916265326132)) = box12112_21_gram834_run0 := by decide +kernel

private theorem box12112_21_gram834_run : box12112_21_gram833_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391728575637263936292717683b2637263916265326132) = box12112_21_gram834_run0 :=
  box12112_21_gram834_run0_eq

private def box12112_21_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram834_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram834_left : Option (Grid 12) := box12112_21_gram834_leftRows.map Grid.ofRows
private theorem box12112_21_gram834_left_eq : splitChild? row12112Orientation.signs box12112_21_gram834_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram834_left := by decide +kernel

private def box12112_21_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram834_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram834_right : Option (Grid 12) := box12112_21_gram834_rightRows.map Grid.ofRows
private theorem box12112_21_gram834_right_eq : splitChild? row12112Orientation.signs box12112_21_gram834_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram834_right := by decide +kernel

private def box12112_21_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram834_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_21_gram835_run0 : Option (Grid 12) := box12112_21_gram835_run0Rows.map Grid.ofRows
private theorem box12112_21_gram835_run0_eq : (box12112_21_gram834_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285)) = box12112_21_gram835_run0 := by decide +kernel

private theorem box12112_21_gram835_run : box12112_21_gram834_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285) = box12112_21_gram835_run0 :=
  box12112_21_gram835_run0_eq

private def box12112_21_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram835_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram835_left : Option (Grid 12) := box12112_21_gram835_leftRows.map Grid.ofRows
private theorem box12112_21_gram835_left_eq : splitChild? row12112Orientation.signs box12112_21_gram835_run0 0 0 2 3 (81273474895520) false = box12112_21_gram835_left := by decide +kernel

private def box12112_21_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram835_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram835_right : Option (Grid 12) := box12112_21_gram835_rightRows.map Grid.ofRows
private theorem box12112_21_gram835_right_eq : splitChild? row12112Orientation.signs box12112_21_gram835_run0 0 0 2 3 (81273474895520) true = box12112_21_gram835_right := by decide +kernel

private def box12112_21_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram835_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b372b1726532713251327283538291626132))).map Grid.toRows)
private def box12112_21_gram836_run0 : Option (Grid 12) := box12112_21_gram836_run0Rows.map Grid.ofRows
private theorem box12112_21_gram836_run0_eq : (box12112_21_gram835_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b372b1726532713251327283538291626132)) = box12112_21_gram836_run0 := by decide +kernel

private theorem box12112_21_gram836_run : box12112_21_gram835_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b372b1726532713251327283538291626132) = box12112_21_gram836_run0 :=
  box12112_21_gram836_run0_eq

def box12112_21_gram836 : Tree 12 := .close 12 0xb1a5a194b563b372b1726532713251327283538291626132
private theorem box12112_21_gram836_checked : box12112_21_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram835_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram836_run (by decide +kernel)

private def box12112_21_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram835_right.bind (run row12112Orientation.signs 26 0xb241b4214296b172b4324321643042107285b263b3724031752143217285728371837563b2634253b37281526532513260322130))).map Grid.toRows)
private def box12112_21_gram837_run0 : Option (Grid 12) := box12112_21_gram837_run0Rows.map Grid.ofRows
private theorem box12112_21_gram837_run0_eq : (box12112_21_gram835_right.bind (run row12112Orientation.signs 26 0xb241b4214296b172b4324321643042107285b263b3724031752143217285728371837563b2634253b37281526532513260322130)) = box12112_21_gram837_run0 := by decide +kernel

private theorem box12112_21_gram837_run : box12112_21_gram835_right.bind (run row12112Orientation.signs 26 0xb241b4214296b172b4324321643042107285b263b3724031752143217285728371837563b2634253b37281526532513260322130) = box12112_21_gram837_run0 :=
  box12112_21_gram837_run0_eq

def box12112_21_gram837 : Tree 12 := .close 26 0xb241b4214296b172b4324321643042107285b263b3724031752143217285728371837563b2634253b37281526532513260322130
private theorem box12112_21_gram837_checked : box12112_21_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram835_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram837_run (by decide +kernel)

def box12112_21_gram835 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285 2 3 (81273474895520) box12112_21_gram836 box12112_21_gram837
private theorem box12112_21_gram835_checked : box12112_21_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram834_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram835_run box12112_21_gram835_left_eq box12112_21_gram835_right_eq box12112_21_gram836_checked box12112_21_gram837_checked

private def box12112_21_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram834_right.bind (run row12112Orientation.signs 22 0x42b34263b453b3726451435154bab563b263b453b372b43251324321549642857283b563958265825382b372))).map Grid.toRows)
private def box12112_21_gram838_run0 : Option (Grid 12) := box12112_21_gram838_run0Rows.map Grid.ofRows
private theorem box12112_21_gram838_run0_eq : (box12112_21_gram834_right.bind (run row12112Orientation.signs 22 0x42b34263b453b3726451435154bab563b263b453b372b43251324321549642857283b563958265825382b372)) = box12112_21_gram838_run0 := by decide +kernel

private theorem box12112_21_gram838_run : box12112_21_gram834_right.bind (run row12112Orientation.signs 22 0x42b34263b453b3726451435154bab563b263b453b372b43251324321549642857283b563958265825382b372) = box12112_21_gram838_run0 :=
  box12112_21_gram838_run0_eq

def box12112_21_gram838 : Tree 12 := .close 22 0x42b34263b453b3726451435154bab563b263b453b372b43251324321549642857283b563958265825382b372
private theorem box12112_21_gram838_checked : box12112_21_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram838_run (by decide +kernel)

def box12112_21_gram834 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391728575637263936292717683b2637263916265326132 2 8 (-104969822908417) box12112_21_gram835 box12112_21_gram838
private theorem box12112_21_gram834_checked : box12112_21_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram833_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram834_run box12112_21_gram834_left_eq box12112_21_gram834_right_eq box12112_21_gram835_checked box12112_21_gram838_checked

private def box12112_21_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram833_right.bind (run row12112Orientation.signs 12 0x421072854031756372634391a19476839362916265326132))).map Grid.toRows)
private def box12112_21_gram839_run0 : Option (Grid 12) := box12112_21_gram839_run0Rows.map Grid.ofRows
private theorem box12112_21_gram839_run0_eq : (box12112_21_gram833_right.bind (run row12112Orientation.signs 12 0x421072854031756372634391a19476839362916265326132)) = box12112_21_gram839_run0 := by decide +kernel

private theorem box12112_21_gram839_run : box12112_21_gram833_right.bind (run row12112Orientation.signs 12 0x421072854031756372634391a19476839362916265326132) = box12112_21_gram839_run0 :=
  box12112_21_gram839_run0_eq

private def box12112_21_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram839_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram839_left : Option (Grid 12) := box12112_21_gram839_leftRows.map Grid.ofRows
private theorem box12112_21_gram839_left_eq : splitChild? row12112Orientation.signs box12112_21_gram839_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram839_left := by decide +kernel

private def box12112_21_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram839_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram839_right : Option (Grid 12) := box12112_21_gram839_rightRows.map Grid.ofRows
private theorem box12112_21_gram839_right_eq : splitChild? row12112Orientation.signs box12112_21_gram839_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram839_right := by decide +kernel

private def box12112_21_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram839_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_21_gram840_run0 : Option (Grid 12) := box12112_21_gram840_run0Rows.map Grid.ofRows
private theorem box12112_21_gram840_run0_eq : (box12112_21_gram839_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b3727285b263)) = box12112_21_gram840_run0 := by decide +kernel

private theorem box12112_21_gram840_run : box12112_21_gram839_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b3727285b263) = box12112_21_gram840_run0 :=
  box12112_21_gram840_run0_eq

private def box12112_21_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram840_run0 0 0 2 3 (81273474895520) false).map Grid.toRows)
private def box12112_21_gram840_left : Option (Grid 12) := box12112_21_gram840_leftRows.map Grid.ofRows
private theorem box12112_21_gram840_left_eq : splitChild? row12112Orientation.signs box12112_21_gram840_run0 0 0 2 3 (81273474895520) false = box12112_21_gram840_left := by decide +kernel

private def box12112_21_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram840_run0 0 0 2 3 (81273474895520) true).map Grid.toRows)
private def box12112_21_gram840_right : Option (Grid 12) := box12112_21_gram840_rightRows.map Grid.ofRows
private theorem box12112_21_gram840_right_eq : splitChild? row12112Orientation.signs box12112_21_gram840_run0 0 0 2 3 (81273474895520) true = box12112_21_gram840_right := by decide +kernel

private def box12112_21_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram840_left.bind (run row12112Orientation.signs 24 0x42b3b463b263426343b2b372b43264514351425154ba7283b563b263726342535382b372b3626532b432513243212130))).map Grid.toRows)
private def box12112_21_gram841_run0 : Option (Grid 12) := box12112_21_gram841_run0Rows.map Grid.ofRows
private theorem box12112_21_gram841_run0_eq : (box12112_21_gram840_left.bind (run row12112Orientation.signs 24 0x42b3b463b263426343b2b372b43264514351425154ba7283b563b263726342535382b372b3626532b432513243212130)) = box12112_21_gram841_run0 := by decide +kernel

private theorem box12112_21_gram841_run : box12112_21_gram840_left.bind (run row12112Orientation.signs 24 0x42b3b463b263426343b2b372b43264514351425154ba7283b563b263726342535382b372b3626532b432513243212130) = box12112_21_gram841_run0 :=
  box12112_21_gram841_run0_eq

def box12112_21_gram841 : Tree 12 := .close 24 0x42b3b463b263426343b2b372b43264514351425154ba7283b563b263726342535382b372b3626532b432513243212130
private theorem box12112_21_gram841_checked : box12112_21_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram840_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram841_run (by decide +kernel)

private def box12112_21_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram840_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4324321643042106032403143212130))).map Grid.toRows)
private def box12112_21_gram842_run0 : Option (Grid 12) := box12112_21_gram842_run0Rows.map Grid.ofRows
private theorem box12112_21_gram842_run0_eq : (box12112_21_gram840_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4324321643042106032403143212130)) = box12112_21_gram842_run0 := by decide +kernel

private theorem box12112_21_gram842_run : box12112_21_gram840_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4324321643042106032403143212130) = box12112_21_gram842_run0 :=
  box12112_21_gram842_run0_eq

def box12112_21_gram842 : Tree 12 := .close 12 0xb241b4214296b172b4324321643042106032403143212130
private theorem box12112_21_gram842_checked : box12112_21_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram840_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram842_run (by decide +kernel)

def box12112_21_gram840 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b3727285b263 2 3 (81273474895520) box12112_21_gram841 box12112_21_gram842
private theorem box12112_21_gram840_checked : box12112_21_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram839_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram840_run box12112_21_gram840_left_eq box12112_21_gram840_right_eq box12112_21_gram841_checked box12112_21_gram842_checked

private def box12112_21_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram839_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b2636382b37286526532713251327283b2635382))).map Grid.toRows)
private def box12112_21_gram843_run0 : Option (Grid 12) := box12112_21_gram843_run0Rows.map Grid.ofRows
private theorem box12112_21_gram843_run0_eq : (box12112_21_gram839_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b2636382b37286526532713251327283b2635382)) = box12112_21_gram843_run0 := by decide +kernel

private theorem box12112_21_gram843_run : box12112_21_gram839_right.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b2636382b37286526532713251327283b2635382) = box12112_21_gram843_run0 :=
  box12112_21_gram843_run0_eq

def box12112_21_gram843 : Tree 12 := .close 13 0x21b7b1a5b563b2636382b37286526532713251327283b2635382
private theorem box12112_21_gram843_checked : box12112_21_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram839_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram843_run (by decide +kernel)

def box12112_21_gram839 : Tree 12 := .split 12 0x421072854031756372634391a19476839362916265326132 2 8 (-104969822908417) box12112_21_gram840 box12112_21_gram843
private theorem box12112_21_gram839_checked : box12112_21_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram833_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram839_run box12112_21_gram839_left_eq box12112_21_gram839_right_eq box12112_21_gram840_checked box12112_21_gram843_checked

def box12112_21_gram833 : Tree 12 := .split 4 0xb162613292712130 3 6 (77331724767431) box12112_21_gram834 box12112_21_gram839
private theorem box12112_21_gram833_checked : box12112_21_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram831_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram833_run box12112_21_gram833_left_eq box12112_21_gram833_right_eq box12112_21_gram834_checked box12112_21_gram839_checked

def box12112_21_gram831 : Tree 12 := .split 1 0x7285 2 3 (73227350223640) box12112_21_gram832 box12112_21_gram833
private theorem box12112_21_gram831_checked : box12112_21_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram830_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram831_run box12112_21_gram831_left_eq box12112_21_gram831_right_eq box12112_21_gram832_checked box12112_21_gram833_checked

private def box12112_21_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram830_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632))).map Grid.toRows)
private def box12112_21_gram844_run0 : Option (Grid 12) := box12112_21_gram844_run0Rows.map Grid.ofRows
private theorem box12112_21_gram844_run0_eq : (box12112_21_gram830_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632)) = box12112_21_gram844_run0 := by decide +kernel

private theorem box12112_21_gram844_run : box12112_21_gram830_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632) = box12112_21_gram844_run0 :=
  box12112_21_gram844_run0_eq

def box12112_21_gram844 : Tree 12 := .close 8 0x97109086708370636082806286528632
private theorem box12112_21_gram844_checked : box12112_21_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram830_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram844_run (by decide +kernel)

def box12112_21_gram830 : Tree 12 := .split 10 0x9062927172857563726376835162653261326032 2 8 (-93538505663266) box12112_21_gram831 box12112_21_gram844
private theorem box12112_21_gram830_checked : box12112_21_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram829_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram830_run box12112_21_gram830_left_eq box12112_21_gram830_right_eq box12112_21_gram831_checked box12112_21_gram844_checked

private def box12112_21_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram829_right.bind (run row12112Orientation.signs 10 0xb120768375637263b06350638652653261326032))).map Grid.toRows)
private def box12112_21_gram845_run0 : Option (Grid 12) := box12112_21_gram845_run0Rows.map Grid.ofRows
private theorem box12112_21_gram845_run0_eq : (box12112_21_gram829_right.bind (run row12112Orientation.signs 10 0xb120768375637263b06350638652653261326032)) = box12112_21_gram845_run0 := by decide +kernel

private theorem box12112_21_gram845_run : box12112_21_gram829_right.bind (run row12112Orientation.signs 10 0xb120768375637263b06350638652653261326032) = box12112_21_gram845_run0 :=
  box12112_21_gram845_run0_eq

private def box12112_21_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram845_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram845_left : Option (Grid 12) := box12112_21_gram845_leftRows.map Grid.ofRows
private theorem box12112_21_gram845_left_eq : splitChild? row12112Orientation.signs box12112_21_gram845_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram845_left := by decide +kernel

private def box12112_21_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram845_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram845_right : Option (Grid 12) := box12112_21_gram845_rightRows.map Grid.ofRows
private theorem box12112_21_gram845_right_eq : splitChild? row12112Orientation.signs box12112_21_gram845_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram845_right := by decide +kernel

private def box12112_21_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram845_left.bind (run row12112Orientation.signs 2 0x51207285))).map Grid.toRows)
private def box12112_21_gram846_run0 : Option (Grid 12) := box12112_21_gram846_run0Rows.map Grid.ofRows
private theorem box12112_21_gram846_run0_eq : (box12112_21_gram845_left.bind (run row12112Orientation.signs 2 0x51207285)) = box12112_21_gram846_run0 := by decide +kernel

private theorem box12112_21_gram846_run : box12112_21_gram845_left.bind (run row12112Orientation.signs 2 0x51207285) = box12112_21_gram846_run0 :=
  box12112_21_gram846_run0_eq

private def box12112_21_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram846_run0 0 0 2 3 (73227350223640) false).map Grid.toRows)
private def box12112_21_gram846_left : Option (Grid 12) := box12112_21_gram846_leftRows.map Grid.ofRows
private theorem box12112_21_gram846_left_eq : splitChild? row12112Orientation.signs box12112_21_gram846_run0 0 0 2 3 (73227350223640) false = box12112_21_gram846_left := by decide +kernel

private def box12112_21_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram846_run0 0 0 2 3 (73227350223640) true).map Grid.toRows)
private def box12112_21_gram846_right : Option (Grid 12) := box12112_21_gram846_rightRows.map Grid.ofRows
private theorem box12112_21_gram846_right_eq : splitChild? row12112Orientation.signs box12112_21_gram846_run0 0 0 2 3 (73227350223640) true = box12112_21_gram846_right := by decide +kernel

private def box12112_21_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram846_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130))).map Grid.toRows)
private def box12112_21_gram847_run0 : Option (Grid 12) := box12112_21_gram847_run0Rows.map Grid.ofRows
private theorem box12112_21_gram847_run0_eq : (box12112_21_gram846_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130)) = box12112_21_gram847_run0 := by decide +kernel

private theorem box12112_21_gram847_run : box12112_21_gram846_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130) = box12112_21_gram847_run0 :=
  box12112_21_gram847_run0_eq

def box12112_21_gram847 : Tree 12 := .close 7 0x2183816281528632613251322130
private theorem box12112_21_gram847_checked : box12112_21_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram847_run (by decide +kernel)

private def box12112_21_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram846_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b3624210b263b3724031b263b3724391728593629271752172857563b263726391626132513292712130))).map Grid.toRows)
private def box12112_21_gram848_run0 : Option (Grid 12) := box12112_21_gram848_run0Rows.map Grid.ofRows
private theorem box12112_21_gram848_run0_eq : (box12112_21_gram846_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b3624210b263b3724031b263b3724391728593629271752172857563b263726391626132513292712130)) = box12112_21_gram848_run0 := by decide +kernel

private def box12112_21_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram848_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_21_gram848_run32 : Option (Grid 12) := box12112_21_gram848_run32Rows.map Grid.ofRows
private theorem box12112_21_gram848_run32_eq : (box12112_21_gram848_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_21_gram848_run32 := by decide +kernel

private theorem box12112_21_gram848_run : box12112_21_gram846_right.bind (run row12112Orientation.signs 34 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b3624210b263b3724031b263b3724391728593629271752172857563b263726391626132513292712130) = box12112_21_gram848_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b3624210b263b3724031b263b3724391728593629271752172857563b263726391626132513292712130 box12112_21_gram848_run0_eq (box12112_21_gram848_run32_eq)

private def box12112_21_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram848_run32 0 0 3 6 (101062625376039) false).map Grid.toRows)
private def box12112_21_gram848_left : Option (Grid 12) := box12112_21_gram848_leftRows.map Grid.ofRows
private theorem box12112_21_gram848_left_eq : splitChild? row12112Orientation.signs box12112_21_gram848_run32 0 0 3 6 (101062625376039) false = box12112_21_gram848_left := by decide +kernel

private def box12112_21_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram848_run32 0 0 3 6 (101062625376039) true).map Grid.toRows)
private def box12112_21_gram848_right : Option (Grid 12) := box12112_21_gram848_rightRows.map Grid.ofRows
private theorem box12112_21_gram848_right_eq : splitChild? row12112Orientation.signs box12112_21_gram848_run32 0 0 3 6 (101062625376039) true = box12112_21_gram848_right := by decide +kernel

private def box12112_21_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram848_left.bind (run row12112Orientation.signs 30 0xb241b4214296b172b4326451425154ba4296b563b362b432432164304210b263b3724031432172857563b26372634391768393629162653261326032))).map Grid.toRows)
private def box12112_21_gram849_run0 : Option (Grid 12) := box12112_21_gram849_run0Rows.map Grid.ofRows
private theorem box12112_21_gram849_run0_eq : (box12112_21_gram848_left.bind (run row12112Orientation.signs 30 0xb241b4214296b172b4326451425154ba4296b563b362b432432164304210b263b3724031432172857563b26372634391768393629162653261326032)) = box12112_21_gram849_run0 := by decide +kernel

private theorem box12112_21_gram849_run : box12112_21_gram848_left.bind (run row12112Orientation.signs 30 0xb241b4214296b172b4326451425154ba4296b563b362b432432164304210b263b3724031432172857563b26372634391768393629162653261326032) = box12112_21_gram849_run0 :=
  box12112_21_gram849_run0_eq

def box12112_21_gram849 : Tree 12 := .close 30 0xb241b4214296b172b4326451425154ba4296b563b362b432432164304210b263b3724031432172857563b26372634391768393629162653261326032
private theorem box12112_21_gram849_checked : box12112_21_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram848_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram849_run (by decide +kernel)

private def box12112_21_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram848_right.bind (run row12112Orientation.signs 32 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b36243917285a19476837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_21_gram850_run0 : Option (Grid 12) := box12112_21_gram850_run0Rows.map Grid.ofRows
private theorem box12112_21_gram850_run0_eq : (box12112_21_gram848_right.bind (run row12112Orientation.signs 32 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b36243917285a19476837563b2637263b372b3629362916265326132)) = box12112_21_gram850_run0 := by decide +kernel

private def box12112_21_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram850_run0.bind (run row12112Orientation.signs 17 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321))).map Grid.toRows)
private def box12112_21_gram850_run32 : Option (Grid 12) := box12112_21_gram850_run32Rows.map Grid.ofRows
private theorem box12112_21_gram850_run32_eq : (box12112_21_gram850_run0.bind (run row12112Orientation.signs 17 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321)) = box12112_21_gram850_run32 := by decide +kernel

private theorem box12112_21_gram850_run : box12112_21_gram848_right.bind (run row12112Orientation.signs 49 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b36243917285a19476837563b2637263b372b3629362916265326132) = box12112_21_gram850_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b36243917285a19476837563b2637263b372b3629362916265326132 box12112_21_gram850_run0_eq (box12112_21_gram850_run32_eq)

def box12112_21_gram850 : Tree 12 := .close 49 0xa142a2b142b1b241b4214296b1a4b263b453b582b372b172b362a152645142514321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b36243917285a19476837563b2637263b372b3629362916265326132
private theorem box12112_21_gram850_checked : box12112_21_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram848_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram850_run (by decide +kernel)

def box12112_21_gram848 : Tree 12 := .split 34 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b3624210b263b3724031b263b3724391728593629271752172857563b263726391626132513292712130 3 6 (101062625376039) box12112_21_gram849 box12112_21_gram850
private theorem box12112_21_gram848_checked : box12112_21_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram846_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram848_run box12112_21_gram848_left_eq box12112_21_gram848_right_eq box12112_21_gram849_checked box12112_21_gram850_checked

def box12112_21_gram846 : Tree 12 := .split 2 0x51207285 2 3 (73227350223640) box12112_21_gram847 box12112_21_gram848
private theorem box12112_21_gram846_checked : box12112_21_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram845_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram846_run box12112_21_gram846_left_eq box12112_21_gram846_right_eq box12112_21_gram847_checked box12112_21_gram848_checked

private def box12112_21_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram845_right.bind (run row12112Orientation.signs 5 0x32102183816286328620))).map Grid.toRows)
private def box12112_21_gram851_run0 : Option (Grid 12) := box12112_21_gram851_run0Rows.map Grid.ofRows
private theorem box12112_21_gram851_run0_eq : (box12112_21_gram845_right.bind (run row12112Orientation.signs 5 0x32102183816286328620)) = box12112_21_gram851_run0 := by decide +kernel

private theorem box12112_21_gram851_run : box12112_21_gram845_right.bind (run row12112Orientation.signs 5 0x32102183816286328620) = box12112_21_gram851_run0 :=
  box12112_21_gram851_run0_eq

def box12112_21_gram851 : Tree 12 := .close 5 0x32102183816286328620
private theorem box12112_21_gram851_checked : box12112_21_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram845_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram851_run (by decide +kernel)

def box12112_21_gram845 : Tree 12 := .split 10 0xb120768375637263b06350638652653261326032 2 8 (-93538505663266) box12112_21_gram846 box12112_21_gram851
private theorem box12112_21_gram845_checked : box12112_21_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram829_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram845_run box12112_21_gram845_left_eq box12112_21_gram845_right_eq box12112_21_gram846_checked box12112_21_gram851_checked

def box12112_21_gram829 : Tree 12 := .split 1 0x2130 3 6 (89197175071735) box12112_21_gram830 box12112_21_gram845
private theorem box12112_21_gram829_checked : box12112_21_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram825_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram829_run box12112_21_gram829_left_eq box12112_21_gram829_right_eq box12112_21_gram830_checked box12112_21_gram845_checked

def box12112_21_gram825 : Tree 12 := .split 1 0x6582 2 3 (57135100879880) box12112_21_gram826 box12112_21_gram829
private theorem box12112_21_gram825_checked : box12112_21_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram825_run box12112_21_gram825_left_eq box12112_21_gram825_right_eq box12112_21_gram826_checked box12112_21_gram829_checked

private theorem box12112_21_gram852_run : box12112_21_gram824_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram824_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram824_right

private def box12112_21_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram824_right 0 0 2 3 (57135100879880) false).map Grid.toRows)
private def box12112_21_gram852_left : Option (Grid 12) := box12112_21_gram852_leftRows.map Grid.ofRows
private theorem box12112_21_gram852_left_eq : splitChild? row12112Orientation.signs box12112_21_gram824_right 0 0 2 3 (57135100879880) false = box12112_21_gram852_left := by decide +kernel

private def box12112_21_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram824_right 0 0 2 3 (57135100879880) true).map Grid.toRows)
private def box12112_21_gram852_right : Option (Grid 12) := box12112_21_gram852_rightRows.map Grid.ofRows
private theorem box12112_21_gram852_right_eq : splitChild? row12112Orientation.signs box12112_21_gram824_right 0 0 2 3 (57135100879880) true = box12112_21_gram852_right := by decide +kernel

private def box12112_21_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram852_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032))).map Grid.toRows)
private def box12112_21_gram853_run0 : Option (Grid 12) := box12112_21_gram853_run0Rows.map Grid.ofRows
private theorem box12112_21_gram853_run0_eq : (box12112_21_gram852_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032)) = box12112_21_gram853_run0 := by decide +kernel

private theorem box12112_21_gram853_run : box12112_21_gram852_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032) = box12112_21_gram853_run0 :=
  box12112_21_gram853_run0_eq

def box12112_21_gram853 : Tree 12 := .close 8 0x60526532658250628620658260826032
private theorem box12112_21_gram853_checked : box12112_21_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram852_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram853_run (by decide +kernel)

private def box12112_21_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram852_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_21_gram854_run0 : Option (Grid 12) := box12112_21_gram854_run0Rows.map Grid.ofRows
private theorem box12112_21_gram854_run0_eq : (box12112_21_gram852_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_21_gram854_run0 := by decide +kernel

private theorem box12112_21_gram854_run : box12112_21_gram852_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_21_gram854_run0 :=
  box12112_21_gram854_run0_eq

def box12112_21_gram854 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_21_gram854_checked : box12112_21_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram852_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram854_run (by decide +kernel)

def box12112_21_gram852 : Tree 12 := .split 0 0x0 2 3 (57135100879880) box12112_21_gram853 box12112_21_gram854
private theorem box12112_21_gram852_checked : box12112_21_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram824_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram852_run box12112_21_gram852_left_eq box12112_21_gram852_right_eq box12112_21_gram853_checked box12112_21_gram854_checked

def box12112_21_gram824 : Tree 12 := .split 2 0x61308673 2 8 (-70675871172964) box12112_21_gram825 box12112_21_gram852
theorem box12112_21_gram824_checked : box12112_21_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram766_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram824_run box12112_21_gram824_left_eq box12112_21_gram824_right_eq box12112_21_gram825_checked box12112_21_gram852_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
