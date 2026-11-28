module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram444_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_15_gram445_run0 : Option (Grid 12) := box12112_15_gram445_run0Rows.map Grid.ofRows
private theorem box12112_15_gram445_run0_eq : (box12112_15_gram444_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_15_gram445_run0 := by decide +kernel

private theorem box12112_15_gram445_run : box12112_15_gram444_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_15_gram445_run0 :=
  box12112_15_gram445_run0_eq

private def box12112_15_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram445_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram445_left : Option (Grid 12) := box12112_15_gram445_leftRows.map Grid.ofRows
private theorem box12112_15_gram445_left_eq : splitChild? row12112Orientation.signs box12112_15_gram445_run0 0 0 3 6 (39420056558376) false = box12112_15_gram445_left := by decide +kernel

private def box12112_15_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram445_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram445_right : Option (Grid 12) := box12112_15_gram445_rightRows.map Grid.ofRows
private theorem box12112_15_gram445_right_eq : splitChild? row12112Orientation.signs box12112_15_gram445_run0 0 0 3 6 (39420056558376) true = box12112_15_gram445_right := by decide +kernel

private def box12112_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram445_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_15_gram446_run0 : Option (Grid 12) := box12112_15_gram446_run0Rows.map Grid.ofRows
private theorem box12112_15_gram446_run0_eq : (box12112_15_gram445_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_15_gram446_run0 := by decide +kernel

private theorem box12112_15_gram446_run : box12112_15_gram445_left.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_15_gram446_run0 :=
  box12112_15_gram446_run0_eq

private def box12112_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram446_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram446_left : Option (Grid 12) := box12112_15_gram446_leftRows.map Grid.ofRows
private theorem box12112_15_gram446_left_eq : splitChild? row12112Orientation.signs box12112_15_gram446_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram446_left := by decide +kernel

private def box12112_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram446_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram446_right : Option (Grid 12) := box12112_15_gram446_rightRows.map Grid.ofRows
private theorem box12112_15_gram446_right_eq : splitChild? row12112Orientation.signs box12112_15_gram446_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram446_right := by decide +kernel

private theorem box12112_15_gram447_run : box12112_15_gram446_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram446_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram446_left

private def box12112_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram446_left 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram447_left : Option (Grid 12) := box12112_15_gram447_leftRows.map Grid.ofRows
private theorem box12112_15_gram447_left_eq : splitChild? row12112Orientation.signs box12112_15_gram446_left 0 0 2 3 (35698171143084) false = box12112_15_gram447_left := by decide +kernel

private def box12112_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram446_left 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram447_right : Option (Grid 12) := box12112_15_gram447_rightRows.map Grid.ofRows
private theorem box12112_15_gram447_right_eq : splitChild? row12112Orientation.signs box12112_15_gram446_left 0 0 2 3 (35698171143084) true = box12112_15_gram447_right := by decide +kernel

private def box12112_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram447_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b163b3727283b263b372728575324210728572837563b263653251322130))).map Grid.toRows)
private def box12112_15_gram448_run0 : Option (Grid 12) := box12112_15_gram448_run0Rows.map Grid.ofRows
private theorem box12112_15_gram448_run0_eq : (box12112_15_gram447_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b163b3727283b263b372728575324210728572837563b263653251322130)) = box12112_15_gram448_run0 := by decide +kernel

private theorem box12112_15_gram448_run : box12112_15_gram447_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b163b3727283b263b372728575324210728572837563b263653251322130) = box12112_15_gram448_run0 :=
  box12112_15_gram448_run0_eq

private def box12112_15_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram448_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram448_left : Option (Grid 12) := box12112_15_gram448_leftRows.map Grid.ofRows
private theorem box12112_15_gram448_left_eq : splitChild? row12112Orientation.signs box12112_15_gram448_run0 0 0 3 6 (27468391284405) false = box12112_15_gram448_left := by decide +kernel

private def box12112_15_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram448_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram448_right : Option (Grid 12) := box12112_15_gram448_rightRows.map Grid.ofRows
private theorem box12112_15_gram448_right_eq : splitChild? row12112Orientation.signs box12112_15_gram448_run0 0 0 3 6 (27468391284405) true = box12112_15_gram448_right := by decide +kernel

private def box12112_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram448_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150415031403154ba51bab1a4a154b563b45343b2b372b432b1324251431054bab563b2637263b4324031431043b2b3724251403154ba76b3b563b263726343b2b372425154ba76b3b563b2635163b3726132))).map Grid.toRows)
private def box12112_15_gram449_run0 : Option (Grid 12) := box12112_15_gram449_run0Rows.map Grid.ofRows
private theorem box12112_15_gram449_run0_eq : (box12112_15_gram448_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150415031403154ba51bab1a4a154b563b45343b2b372b432b1324251431054bab563b2637263b4324031431043b2b3724251403154ba76b3b563b263726343b2b372425154ba76b3b563b2635163b3726132)) = box12112_15_gram449_run0 := by decide +kernel

private def box12112_15_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram449_run0.bind (run row12112Orientation.signs 12 0xa052a2b1a05150415031403154ba51bab1a4a154b563b453))).map Grid.toRows)
private def box12112_15_gram449_run32 : Option (Grid 12) := box12112_15_gram449_run32Rows.map Grid.ofRows
private theorem box12112_15_gram449_run32_eq : (box12112_15_gram449_run0.bind (run row12112Orientation.signs 12 0xa052a2b1a05150415031403154ba51bab1a4a154b563b453)) = box12112_15_gram449_run32 := by decide +kernel

private theorem box12112_15_gram449_run : box12112_15_gram448_left.bind (run row12112Orientation.signs 44 0xa052a2b1a05150415031403154ba51bab1a4a154b563b45343b2b372b432b1324251431054bab563b2637263b4324031431043b2b3724251403154ba76b3b563b263726343b2b372425154ba76b3b563b2635163b3726132) = box12112_15_gram449_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa052a2b1a05150415031403154ba51bab1a4a154b563b45343b2b372b432b1324251431054bab563b2637263b4324031431043b2b3724251403154ba76b3b563b263726343b2b372425154ba76b3b563b2635163b3726132 box12112_15_gram449_run0_eq (box12112_15_gram449_run32_eq)

def box12112_15_gram449 : Tree 12 := .close 44 0xa052a2b1a05150415031403154ba51bab1a4a154b563b45343b2b372b432b1324251431054bab563b2637263b4324031431043b2b3724251403154ba76b3b563b263726343b2b372425154ba76b3b563b2635163b3726132
private theorem box12112_15_gram449_checked : box12112_15_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram449_run (by decide +kernel)

private def box12112_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram448_right.bind (run row12112Orientation.signs 26 0xb1a4a154b453b132431054bab563b4324031431043b2b3724031b263726343b2b372425154ba76b3b563b2635163b37265326132))).map Grid.toRows)
private def box12112_15_gram450_run0 : Option (Grid 12) := box12112_15_gram450_run0Rows.map Grid.ofRows
private theorem box12112_15_gram450_run0_eq : (box12112_15_gram448_right.bind (run row12112Orientation.signs 26 0xb1a4a154b453b132431054bab563b4324031431043b2b3724031b263726343b2b372425154ba76b3b563b2635163b37265326132)) = box12112_15_gram450_run0 := by decide +kernel

private theorem box12112_15_gram450_run : box12112_15_gram448_right.bind (run row12112Orientation.signs 26 0xb1a4a154b453b132431054bab563b4324031431043b2b3724031b263726343b2b372425154ba76b3b563b2635163b37265326132) = box12112_15_gram450_run0 :=
  box12112_15_gram450_run0_eq

def box12112_15_gram450 : Tree 12 := .close 26 0xb1a4a154b453b132431054bab563b4324031431043b2b3724031b263726343b2b372425154ba76b3b563b2635163b37265326132
private theorem box12112_15_gram450_checked : box12112_15_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram450_run (by decide +kernel)

def box12112_15_gram448 : Tree 12 := .split 20 0xb263b372b263b372b263b163b3727283b263b372728575324210728572837563b263653251322130 3 6 (27468391284405) box12112_15_gram449 box12112_15_gram450
private theorem box12112_15_gram448_checked : box12112_15_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram447_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram448_run box12112_15_gram448_left_eq box12112_15_gram448_right_eq box12112_15_gram449_checked box12112_15_gram450_checked

private def box12112_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram447_right.bind (run row12112Orientation.signs 15 0x7285753272857532728550327521728572835063b1626132513260322130))).map Grid.toRows)
private def box12112_15_gram451_run0 : Option (Grid 12) := box12112_15_gram451_run0Rows.map Grid.ofRows
private theorem box12112_15_gram451_run0_eq : (box12112_15_gram447_right.bind (run row12112Orientation.signs 15 0x7285753272857532728550327521728572835063b1626132513260322130)) = box12112_15_gram451_run0 := by decide +kernel

private theorem box12112_15_gram451_run : box12112_15_gram447_right.bind (run row12112Orientation.signs 15 0x7285753272857532728550327521728572835063b1626132513260322130) = box12112_15_gram451_run0 :=
  box12112_15_gram451_run0_eq

private def box12112_15_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram451_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram451_left : Option (Grid 12) := box12112_15_gram451_leftRows.map Grid.ofRows
private theorem box12112_15_gram451_left_eq : splitChild? row12112Orientation.signs box12112_15_gram451_run0 0 0 3 6 (27468391284405) false = box12112_15_gram451_left := by decide +kernel

private def box12112_15_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram451_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram451_right : Option (Grid 12) := box12112_15_gram451_rightRows.map Grid.ofRows
private theorem box12112_15_gram451_right_eq : splitChild? row12112Orientation.signs box12112_15_gram451_run0 0 0 3 6 (27468391284405) true = box12112_15_gram451_right := by decide +kernel

private def box12112_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram451_left.bind (run row12112Orientation.signs 21 0xb132b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b26365327132))).map Grid.toRows)
private def box12112_15_gram452_run0 : Option (Grid 12) := box12112_15_gram452_run0Rows.map Grid.ofRows
private theorem box12112_15_gram452_run0_eq : (box12112_15_gram451_left.bind (run row12112Orientation.signs 21 0xb132b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b26365327132)) = box12112_15_gram452_run0 := by decide +kernel

private theorem box12112_15_gram452_run : box12112_15_gram451_left.bind (run row12112Orientation.signs 21 0xb132b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b26365327132) = box12112_15_gram452_run0 :=
  box12112_15_gram452_run0_eq

private def box12112_15_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram452_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram452_left : Option (Grid 12) := box12112_15_gram452_leftRows.map Grid.ofRows
private theorem box12112_15_gram452_left_eq : splitChild? row12112Orientation.signs box12112_15_gram452_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram452_left := by decide +kernel

private def box12112_15_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram452_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram452_right : Option (Grid 12) := box12112_15_gram452_rightRows.map Grid.ofRows
private theorem box12112_15_gram452_right_eq : splitChild? row12112Orientation.signs box12112_15_gram452_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram452_right := by decide +kernel

private def box12112_15_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram452_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_15_gram453_run0 : Option (Grid 12) := box12112_15_gram453_run0Rows.map Grid.ofRows
private theorem box12112_15_gram453_run0_eq : (box12112_15_gram452_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_15_gram453_run0 := by decide +kernel

private theorem box12112_15_gram453_run : box12112_15_gram452_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_15_gram453_run0 :=
  box12112_15_gram453_run0_eq

def box12112_15_gram453 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_15_gram453_checked : box12112_15_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram453_run (by decide +kernel)

private def box12112_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram452_right.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132))).map Grid.toRows)
private def box12112_15_gram454_run0 : Option (Grid 12) := box12112_15_gram454_run0Rows.map Grid.ofRows
private theorem box12112_15_gram454_run0_eq : (box12112_15_gram452_right.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132)) = box12112_15_gram454_run0 := by decide +kernel

private theorem box12112_15_gram454_run : box12112_15_gram452_right.bind (run row12112Orientation.signs 17 0x51bab1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132) = box12112_15_gram454_run0 :=
  box12112_15_gram454_run0_eq

def box12112_15_gram454 : Tree 12 := .close 17 0x51bab1a5a1949183b563b372b1729362a1527132a2b19271b1a5a194728391838132
private theorem box12112_15_gram454_checked : box12112_15_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram452_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram454_run (by decide +kernel)

def box12112_15_gram452 : Tree 12 := .split 21 0xb132b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b26365327132 2 8 (-148913746987459) box12112_15_gram453 box12112_15_gram454
private theorem box12112_15_gram452_checked : box12112_15_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram451_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram452_run box12112_15_gram452_left_eq box12112_15_gram452_right_eq box12112_15_gram453_checked box12112_15_gram454_checked

private def box12112_15_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram451_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_15_gram455_run0 : Option (Grid 12) := box12112_15_gram455_run0Rows.map Grid.ofRows
private theorem box12112_15_gram455_run0_eq : (box12112_15_gram451_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372b263b372b263936265329271)) = box12112_15_gram455_run0 := by decide +kernel

private theorem box12112_15_gram455_run : box12112_15_gram451_right.bind (run row12112Orientation.signs 17 0xb132b032b263b372b563b263b372b263b372b263b372b263b372b263936265329271) = box12112_15_gram455_run0 :=
  box12112_15_gram455_run0_eq

private def box12112_15_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram455_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram455_left : Option (Grid 12) := box12112_15_gram455_leftRows.map Grid.ofRows
private theorem box12112_15_gram455_left_eq : splitChild? row12112Orientation.signs box12112_15_gram455_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram455_left := by decide +kernel

private def box12112_15_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram455_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram455_right : Option (Grid 12) := box12112_15_gram455_rightRows.map Grid.ofRows
private theorem box12112_15_gram455_right_eq : splitChild? row12112Orientation.signs box12112_15_gram455_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram455_right := by decide +kernel

private def box12112_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram455_left.bind (run row12112Orientation.signs 9 0xa052a2b1a05151bab1a5a194918350828132))).map Grid.toRows)
private def box12112_15_gram456_run0 : Option (Grid 12) := box12112_15_gram456_run0Rows.map Grid.ofRows
private theorem box12112_15_gram456_run0_eq : (box12112_15_gram455_left.bind (run row12112Orientation.signs 9 0xa052a2b1a05151bab1a5a194918350828132)) = box12112_15_gram456_run0 := by decide +kernel

private theorem box12112_15_gram456_run : box12112_15_gram455_left.bind (run row12112Orientation.signs 9 0xa052a2b1a05151bab1a5a194918350828132) = box12112_15_gram456_run0 :=
  box12112_15_gram456_run0_eq

def box12112_15_gram456 : Tree 12 := .close 9 0xa052a2b1a05151bab1a5a194918350828132
private theorem box12112_15_gram456_checked : box12112_15_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram455_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram456_run (by decide +kernel)

private def box12112_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram455_right.bind (run row12112Orientation.signs 30 0xb251b531b521b321532151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b372b1729172a0527132a285728350828052))).map Grid.toRows)
private def box12112_15_gram457_run0 : Option (Grid 12) := box12112_15_gram457_run0Rows.map Grid.ofRows
private theorem box12112_15_gram457_run0_eq : (box12112_15_gram455_right.bind (run row12112Orientation.signs 30 0xb251b531b521b321532151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b372b1729172a0527132a285728350828052)) = box12112_15_gram457_run0 := by decide +kernel

private theorem box12112_15_gram457_run : box12112_15_gram455_right.bind (run row12112Orientation.signs 30 0xb251b531b521b321532151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b372b1729172a0527132a285728350828052) = box12112_15_gram457_run0 :=
  box12112_15_gram457_run0_eq

def box12112_15_gram457 : Tree 12 := .close 30 0xb251b531b521b321532151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b873b563b263b063b372b1729172a0527132a285728350828052
private theorem box12112_15_gram457_checked : box12112_15_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram455_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram457_run (by decide +kernel)

def box12112_15_gram455 : Tree 12 := .split 17 0xb132b032b263b372b563b263b372b263b372b263b372b263b372b263936265329271 2 8 (-148913746987459) box12112_15_gram456 box12112_15_gram457
private theorem box12112_15_gram455_checked : box12112_15_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram451_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram455_run box12112_15_gram455_left_eq box12112_15_gram455_right_eq box12112_15_gram456_checked box12112_15_gram457_checked

def box12112_15_gram451 : Tree 12 := .split 15 0x7285753272857532728550327521728572835063b1626132513260322130 3 6 (27468391284405) box12112_15_gram452 box12112_15_gram455
private theorem box12112_15_gram451_checked : box12112_15_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram447_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram451_run box12112_15_gram451_left_eq box12112_15_gram451_right_eq box12112_15_gram452_checked box12112_15_gram455_checked

def box12112_15_gram447 : Tree 12 := .split 0 0x0 2 3 (35698171143084) box12112_15_gram448 box12112_15_gram451
private theorem box12112_15_gram447_checked : box12112_15_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram447_run box12112_15_gram447_left_eq box12112_15_gram447_right_eq box12112_15_gram448_checked box12112_15_gram451_checked

private def box12112_15_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram446_right.bind (run row12112Orientation.signs 32 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b8327263653276b3b263b372b263b372b173b263a3b75386b376768372838163863272858652))).map Grid.toRows)
private def box12112_15_gram458_run0 : Option (Grid 12) := box12112_15_gram458_run0Rows.map Grid.ofRows
private theorem box12112_15_gram458_run0_eq : (box12112_15_gram446_right.bind (run row12112Orientation.signs 32 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b8327263653276b3b263b372b263b372b173b263a3b75386b376768372838163863272858652)) = box12112_15_gram458_run0 := by decide +kernel

private def box12112_15_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram458_run0.bind (run row12112Orientation.signs 13 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263))).map Grid.toRows)
private def box12112_15_gram458_run32 : Option (Grid 12) := box12112_15_gram458_run32Rows.map Grid.ofRows
private theorem box12112_15_gram458_run32_eq : (box12112_15_gram458_run0.bind (run row12112Orientation.signs 13 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263)) = box12112_15_gram458_run32 := by decide +kernel

private theorem box12112_15_gram458_run : box12112_15_gram446_right.bind (run row12112Orientation.signs 45 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b8327263653276b3b263b372b263b372b173b263a3b75386b376768372838163863272858652) = box12112_15_gram458_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b8327263653276b3b263b372b263b372b173b263a3b75386b376768372838163863272858652 box12112_15_gram458_run0_eq (box12112_15_gram458_run32_eq)

private def box12112_15_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram458_run32 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram458_left : Option (Grid 12) := box12112_15_gram458_leftRows.map Grid.ofRows
private theorem box12112_15_gram458_left_eq : splitChild? row12112Orientation.signs box12112_15_gram458_run32 0 0 2 3 (35698171143084) false = box12112_15_gram458_left := by decide +kernel

private def box12112_15_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram458_run32 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram458_right : Option (Grid 12) := box12112_15_gram458_rightRows.map Grid.ofRows
private theorem box12112_15_gram458_right_eq : splitChild? row12112Orientation.signs box12112_15_gram458_run32 0 0 2 3 (35698171143084) true = box12112_15_gram458_right := by decide +kernel

private def box12112_15_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram458_left.bind (run row12112Orientation.signs 19 0x51baa1865186a8b5b1a5b873b5635163b372a152b832a63286326532b1328132613251322130))).map Grid.toRows)
private def box12112_15_gram459_run0 : Option (Grid 12) := box12112_15_gram459_run0Rows.map Grid.ofRows
private theorem box12112_15_gram459_run0_eq : (box12112_15_gram458_left.bind (run row12112Orientation.signs 19 0x51baa1865186a8b5b1a5b873b5635163b372a152b832a63286326532b1328132613251322130)) = box12112_15_gram459_run0 := by decide +kernel

private theorem box12112_15_gram459_run : box12112_15_gram458_left.bind (run row12112Orientation.signs 19 0x51baa1865186a8b5b1a5b873b5635163b372a152b832a63286326532b1328132613251322130) = box12112_15_gram459_run0 :=
  box12112_15_gram459_run0_eq

def box12112_15_gram459 : Tree 12 := .close 19 0x51baa1865186a8b5b1a5b873b5635163b372a152b832a63286326532b1328132613251322130
private theorem box12112_15_gram459_checked : box12112_15_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram459_run (by decide +kernel)

private def box12112_15_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram458_right.bind (run row12112Orientation.signs 8 0xb1a5b563b372a1526532b13251322130))).map Grid.toRows)
private def box12112_15_gram460_run0 : Option (Grid 12) := box12112_15_gram460_run0Rows.map Grid.ofRows
private theorem box12112_15_gram460_run0_eq : (box12112_15_gram458_right.bind (run row12112Orientation.signs 8 0xb1a5b563b372a1526532b13251322130)) = box12112_15_gram460_run0 := by decide +kernel

private theorem box12112_15_gram460_run : box12112_15_gram458_right.bind (run row12112Orientation.signs 8 0xb1a5b563b372a1526532b13251322130) = box12112_15_gram460_run0 :=
  box12112_15_gram460_run0_eq

def box12112_15_gram460 : Tree 12 := .close 8 0xb1a5b563b372a1526532b13251322130
private theorem box12112_15_gram460_checked : box12112_15_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram460_run (by decide +kernel)

def box12112_15_gram458 : Tree 12 := .split 45 0xa2b87263b372b832a8b576b3b873b563b2637263b37276b37263b37276b3b2637263b37276b3b2637263b372538676b3b263b372b8327263653276b3b263b372b263b372b173b263a3b75386b376768372838163863272858652 2 3 (35698171143084) box12112_15_gram459 box12112_15_gram460
private theorem box12112_15_gram458_checked : box12112_15_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram458_run box12112_15_gram458_left_eq box12112_15_gram458_right_eq box12112_15_gram459_checked box12112_15_gram460_checked

def box12112_15_gram446 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-137347822306155) box12112_15_gram447 box12112_15_gram458
private theorem box12112_15_gram446_checked : box12112_15_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram446_run box12112_15_gram446_left_eq box12112_15_gram446_right_eq box12112_15_gram447_checked box12112_15_gram458_checked

private def box12112_15_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram445_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_15_gram461_run0 : Option (Grid 12) := box12112_15_gram461_run0Rows.map Grid.ofRows
private theorem box12112_15_gram461_run0_eq : (box12112_15_gram445_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_15_gram461_run0 := by decide +kernel

private theorem box12112_15_gram461_run : box12112_15_gram445_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_15_gram461_run0 :=
  box12112_15_gram461_run0_eq

private def box12112_15_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram461_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram461_left : Option (Grid 12) := box12112_15_gram461_leftRows.map Grid.ofRows
private theorem box12112_15_gram461_left_eq : splitChild? row12112Orientation.signs box12112_15_gram461_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram461_left := by decide +kernel

private def box12112_15_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram461_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram461_right : Option (Grid 12) := box12112_15_gram461_rightRows.map Grid.ofRows
private theorem box12112_15_gram461_right_eq : splitChild? row12112Orientation.signs box12112_15_gram461_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram461_right := by decide +kernel

private def box12112_15_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram461_left.bind (run row12112Orientation.signs 2 0xb173a285))).map Grid.toRows)
private def box12112_15_gram462_run0 : Option (Grid 12) := box12112_15_gram462_run0Rows.map Grid.ofRows
private theorem box12112_15_gram462_run0_eq : (box12112_15_gram461_left.bind (run row12112Orientation.signs 2 0xb173a285)) = box12112_15_gram462_run0 := by decide +kernel

private theorem box12112_15_gram462_run : box12112_15_gram461_left.bind (run row12112Orientation.signs 2 0xb173a285) = box12112_15_gram462_run0 :=
  box12112_15_gram462_run0_eq

private def box12112_15_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram462_run0 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram462_left : Option (Grid 12) := box12112_15_gram462_leftRows.map Grid.ofRows
private theorem box12112_15_gram462_left_eq : splitChild? row12112Orientation.signs box12112_15_gram462_run0 0 0 2 3 (35698171143084) false = box12112_15_gram462_left := by decide +kernel

private def box12112_15_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram462_run0 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram462_right : Option (Grid 12) := box12112_15_gram462_rightRows.map Grid.ofRows
private theorem box12112_15_gram462_right_eq : splitChild? row12112Orientation.signs box12112_15_gram462_run0 0 0 2 3 (35698171143084) true = box12112_15_gram462_right := by decide +kernel

private def box12112_15_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram462_left.bind (run row12112Orientation.signs 19 0xb372b832b263b372a032a3b6b263b3727283b263b3724210728572837563b263653251322130))).map Grid.toRows)
private def box12112_15_gram463_run0 : Option (Grid 12) := box12112_15_gram463_run0Rows.map Grid.ofRows
private theorem box12112_15_gram463_run0_eq : (box12112_15_gram462_left.bind (run row12112Orientation.signs 19 0xb372b832b263b372a032a3b6b263b3727283b263b3724210728572837563b263653251322130)) = box12112_15_gram463_run0 := by decide +kernel

private theorem box12112_15_gram463_run : box12112_15_gram462_left.bind (run row12112Orientation.signs 19 0xb372b832b263b372a032a3b6b263b3727283b263b3724210728572837563b263653251322130) = box12112_15_gram463_run0 :=
  box12112_15_gram463_run0_eq

private def box12112_15_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram463_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram463_left : Option (Grid 12) := box12112_15_gram463_leftRows.map Grid.ofRows
private theorem box12112_15_gram463_left_eq : splitChild? row12112Orientation.signs box12112_15_gram463_run0 0 0 3 6 (51371721832347) false = box12112_15_gram463_left := by decide +kernel

private def box12112_15_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram463_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram463_right : Option (Grid 12) := box12112_15_gram463_rightRows.map Grid.ofRows
private theorem box12112_15_gram463_right_eq : splitChild? row12112Orientation.signs box12112_15_gram463_run0 0 0 3 6 (51371721832347) true = box12112_15_gram463_right := by decide +kernel

private def box12112_15_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram463_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150415031403154ba51ba4365b1a4a154b453431054bab432b1324031431043b2b3724251403154bab563b26343b2b372425154bab563b26351636132))).map Grid.toRows)
private def box12112_15_gram464_run0 : Option (Grid 12) := box12112_15_gram464_run0Rows.map Grid.ofRows
private theorem box12112_15_gram464_run0_eq : (box12112_15_gram463_left.bind (run row12112Orientation.signs 32 0xa052a2b1a05150415031403154ba51ba4365b1a4a154b453431054bab432b1324031431043b2b3724251403154bab563b26343b2b372425154bab563b26351636132)) = box12112_15_gram464_run0 := by decide +kernel

private def box12112_15_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram464_run0.bind (run row12112Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12112_15_gram464_run32 : Option (Grid 12) := box12112_15_gram464_run32Rows.map Grid.ofRows
private theorem box12112_15_gram464_run32_eq : (box12112_15_gram464_run0.bind (run row12112Orientation.signs 1 0xa052)) = box12112_15_gram464_run32 := by decide +kernel

private theorem box12112_15_gram464_run : box12112_15_gram463_left.bind (run row12112Orientation.signs 33 0xa052a2b1a05150415031403154ba51ba4365b1a4a154b453431054bab432b1324031431043b2b3724251403154bab563b26343b2b372425154bab563b26351636132) = box12112_15_gram464_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa052a2b1a05150415031403154ba51ba4365b1a4a154b453431054bab432b1324031431043b2b3724251403154bab563b26343b2b372425154bab563b26351636132 box12112_15_gram464_run0_eq (box12112_15_gram464_run32_eq)

def box12112_15_gram464 : Tree 12 := .close 33 0xa052a2b1a05150415031403154ba51ba4365b1a4a154b453431054bab432b1324031431043b2b3724251403154bab563b26343b2b372425154bab563b26351636132
private theorem box12112_15_gram464_checked : box12112_15_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram464_run (by decide +kernel)

private def box12112_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram463_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b132a132a120a3b8a2b8a0b8a8b5a28582b372b380b3b873b563b2635163b063b362b062653261326032))).map Grid.toRows)
private def box12112_15_gram465_run0 : Option (Grid 12) := box12112_15_gram465_run0Rows.map Grid.ofRows
private theorem box12112_15_gram465_run0_eq : (box12112_15_gram463_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b132a132a120a3b8a2b8a0b8a8b5a28582b372b380b3b873b563b2635163b063b362b062653261326032)) = box12112_15_gram465_run0 := by decide +kernel

private theorem box12112_15_gram465_run : box12112_15_gram463_right.bind (run row12112Orientation.signs 25 0x51bab1a5b563b372b132a132a120a3b8a2b8a0b8a8b5a28582b372b380b3b873b563b2635163b063b362b062653261326032) = box12112_15_gram465_run0 :=
  box12112_15_gram465_run0_eq

def box12112_15_gram465 : Tree 12 := .close 25 0x51bab1a5b563b372b132a132a120a3b8a2b8a0b8a8b5a28582b372b380b3b873b563b2635163b063b362b062653261326032
private theorem box12112_15_gram465_checked : box12112_15_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram465_run (by decide +kernel)

def box12112_15_gram463 : Tree 12 := .split 19 0xb372b832b263b372a032a3b6b263b3727283b263b3724210728572837563b263653251322130 3 6 (51371721832347) box12112_15_gram464 box12112_15_gram465
private theorem box12112_15_gram463_checked : box12112_15_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram463_run box12112_15_gram463_left_eq box12112_15_gram463_right_eq box12112_15_gram464_checked box12112_15_gram465_checked

private def box12112_15_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram462_right.bind (run row12112Orientation.signs 20 0xb263b37292717285b263b37275327285b263b37275327285b263b372753272857532728351322130))).map Grid.toRows)
private def box12112_15_gram466_run0 : Option (Grid 12) := box12112_15_gram466_run0Rows.map Grid.ofRows
private theorem box12112_15_gram466_run0_eq : (box12112_15_gram462_right.bind (run row12112Orientation.signs 20 0xb263b37292717285b263b37275327285b263b37275327285b263b372753272857532728351322130)) = box12112_15_gram466_run0 := by decide +kernel

private theorem box12112_15_gram466_run : box12112_15_gram462_right.bind (run row12112Orientation.signs 20 0xb263b37292717285b263b37275327285b263b37275327285b263b372753272857532728351322130) = box12112_15_gram466_run0 :=
  box12112_15_gram466_run0_eq

private def box12112_15_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram466_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram466_left : Option (Grid 12) := box12112_15_gram466_leftRows.map Grid.ofRows
private theorem box12112_15_gram466_left_eq : splitChild? row12112Orientation.signs box12112_15_gram466_run0 0 0 3 6 (51371721832347) false = box12112_15_gram466_left := by decide +kernel

private def box12112_15_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram466_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram466_right : Option (Grid 12) := box12112_15_gram466_rightRows.map Grid.ofRows
private theorem box12112_15_gram466_right_eq : splitChild? row12112Orientation.signs box12112_15_gram466_run0 0 0 3 6 (51371721832347) true = box12112_15_gram466_right := by decide +kernel

private def box12112_15_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram466_left.bind (run row12112Orientation.signs 6 0xb132b563b263b37293626532))).map Grid.toRows)
private def box12112_15_gram467_run0 : Option (Grid 12) := box12112_15_gram467_run0Rows.map Grid.ofRows
private theorem box12112_15_gram467_run0_eq : (box12112_15_gram466_left.bind (run row12112Orientation.signs 6 0xb132b563b263b37293626532)) = box12112_15_gram467_run0 := by decide +kernel

private theorem box12112_15_gram467_run : box12112_15_gram466_left.bind (run row12112Orientation.signs 6 0xb132b563b263b37293626532) = box12112_15_gram467_run0 :=
  box12112_15_gram467_run0_eq

private def box12112_15_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram467_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram467_left : Option (Grid 12) := box12112_15_gram467_leftRows.map Grid.ofRows
private theorem box12112_15_gram467_left_eq : splitChild? row12112Orientation.signs box12112_15_gram467_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram467_left := by decide +kernel

private def box12112_15_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram467_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram467_right : Option (Grid 12) := box12112_15_gram467_rightRows.map Grid.ofRows
private theorem box12112_15_gram467_right_eq : splitChild? row12112Orientation.signs box12112_15_gram467_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram467_right := by decide +kernel

private def box12112_15_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram467_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132))).map Grid.toRows)
private def box12112_15_gram468_run0 : Option (Grid 12) := box12112_15_gram468_run0Rows.map Grid.ofRows
private theorem box12112_15_gram468_run0_eq : (box12112_15_gram467_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132)) = box12112_15_gram468_run0 := by decide +kernel

private theorem box12112_15_gram468_run : box12112_15_gram467_left.bind (run row12112Orientation.signs 15 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132) = box12112_15_gram468_run0 :=
  box12112_15_gram468_run0_eq

def box12112_15_gram468 : Tree 12 := .close 15 0x51bab1a5a194b563b3729172a1527132a2b1b1a57285a194728391838132
private theorem box12112_15_gram468_checked : box12112_15_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram467_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram468_run (by decide +kernel)

private def box12112_15_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram467_right.bind (run row12112Orientation.signs 19 0xb531b521b321532151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372917271327283))).map Grid.toRows)
private def box12112_15_gram469_run0 : Option (Grid 12) := box12112_15_gram469_run0Rows.map Grid.ofRows
private theorem box12112_15_gram469_run0_eq : (box12112_15_gram467_right.bind (run row12112Orientation.signs 19 0xb531b521b321532151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372917271327283)) = box12112_15_gram469_run0 := by decide +kernel

private theorem box12112_15_gram469_run : box12112_15_gram467_right.bind (run row12112Orientation.signs 19 0xb531b521b321532151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372917271327283) = box12112_15_gram469_run0 :=
  box12112_15_gram469_run0_eq

def box12112_15_gram469 : Tree 12 := .close 19 0xb531b521b321532151bab1a5b563b372a152b132a2b1b1a5a194b563b263b372917271327283
private theorem box12112_15_gram469_checked : box12112_15_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram467_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram469_run (by decide +kernel)

def box12112_15_gram467 : Tree 12 := .split 6 0xb132b563b263b37293626532 2 8 (-148913746987459) box12112_15_gram468 box12112_15_gram469
private theorem box12112_15_gram467_checked : box12112_15_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram467_run box12112_15_gram467_left_eq box12112_15_gram467_right_eq box12112_15_gram468_checked box12112_15_gram469_checked

private def box12112_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram466_right.bind (run row12112Orientation.signs 32 0x51a4a152a2b1546151bab1a5a152a2b1b1a5b563b372a152b132a2b1b263b372b362b132b263b372b362b263b372b36272857563b263b372b362a1947683b263b372b362916265326132))).map Grid.toRows)
private def box12112_15_gram470_run0 : Option (Grid 12) := box12112_15_gram470_run0Rows.map Grid.ofRows
private theorem box12112_15_gram470_run0_eq : (box12112_15_gram466_right.bind (run row12112Orientation.signs 32 0x51a4a152a2b1546151bab1a5a152a2b1b1a5b563b372a152b132a2b1b263b372b362b132b263b372b362b263b372b36272857563b263b372b362a1947683b263b372b362916265326132)) = box12112_15_gram470_run0 := by decide +kernel

private def box12112_15_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram470_run0.bind (run row12112Orientation.signs 5 0x51a4a152a2b1546151ba))).map Grid.toRows)
private def box12112_15_gram470_run32 : Option (Grid 12) := box12112_15_gram470_run32Rows.map Grid.ofRows
private theorem box12112_15_gram470_run32_eq : (box12112_15_gram470_run0.bind (run row12112Orientation.signs 5 0x51a4a152a2b1546151ba)) = box12112_15_gram470_run32 := by decide +kernel

private theorem box12112_15_gram470_run : box12112_15_gram466_right.bind (run row12112Orientation.signs 37 0x51a4a152a2b1546151bab1a5a152a2b1b1a5b563b372a152b132a2b1b263b372b362b132b263b372b362b263b372b36272857563b263b372b362a1947683b263b372b362916265326132) = box12112_15_gram470_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51a4a152a2b1546151bab1a5a152a2b1b1a5b563b372a152b132a2b1b263b372b362b132b263b372b362b263b372b36272857563b263b372b362a1947683b263b372b362916265326132 box12112_15_gram470_run0_eq (box12112_15_gram470_run32_eq)

def box12112_15_gram470 : Tree 12 := .close 37 0x51a4a152a2b1546151bab1a5a152a2b1b1a5b563b372a152b132a2b1b263b372b362b132b263b372b362b263b372b36272857563b263b372b362a1947683b263b372b362916265326132
private theorem box12112_15_gram470_checked : box12112_15_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram470_run (by decide +kernel)

def box12112_15_gram466 : Tree 12 := .split 20 0xb263b37292717285b263b37275327285b263b37275327285b263b372753272857532728351322130 3 6 (51371721832347) box12112_15_gram467 box12112_15_gram470
private theorem box12112_15_gram466_checked : box12112_15_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram466_run box12112_15_gram466_left_eq box12112_15_gram466_right_eq box12112_15_gram467_checked box12112_15_gram470_checked

def box12112_15_gram462 : Tree 12 := .split 2 0xb173a285 2 3 (35698171143084) box12112_15_gram463 box12112_15_gram466
private theorem box12112_15_gram462_checked : box12112_15_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram462_run box12112_15_gram462_left_eq box12112_15_gram462_right_eq box12112_15_gram463_checked box12112_15_gram466_checked

private def box12112_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram461_right.bind (run row12112Orientation.signs 32 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5a3b5a265b873b56343b26532b38742965386928642a581638632a2b886b3b873b832b387a3b6a8b5b873b563b263b372b832b263b372b130b263b063b3727283))).map Grid.toRows)
private def box12112_15_gram471_run0 : Option (Grid 12) := box12112_15_gram471_run0Rows.map Grid.ofRows
private theorem box12112_15_gram471_run0_eq : (box12112_15_gram461_right.bind (run row12112Orientation.signs 32 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5a3b5a265b873b56343b26532b38742965386928642a581638632a2b886b3b873b832b387a3b6a8b5b873b563b263b372b832b263b372b130b263b063b3727283)) = box12112_15_gram471_run0 := by decide +kernel

private def box12112_15_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram471_run0.bind (run row12112Orientation.signs 21 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5))).map Grid.toRows)
private def box12112_15_gram471_run32 : Option (Grid 12) := box12112_15_gram471_run32Rows.map Grid.ofRows
private theorem box12112_15_gram471_run32_eq : (box12112_15_gram471_run0.bind (run row12112Orientation.signs 21 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5)) = box12112_15_gram471_run32 := by decide +kernel

private theorem box12112_15_gram471_run : box12112_15_gram461_right.bind (run row12112Orientation.signs 53 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5a3b5a265b873b56343b26532b38742965386928642a581638632a2b886b3b873b832b387a3b6a8b5b873b563b263b372b832b263b372b130b263b063b3727283) = box12112_15_gram471_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5a3b5a265b873b56343b26532b38742965386928642a581638632a2b886b3b873b832b387a3b6a8b5b873b563b263b372b832b263b372b130b263b063b3727283 box12112_15_gram471_run0_eq (box12112_15_gram471_run32_eq)

def box12112_15_gram471 : Tree 12 := .close 53 0xb1a4b453b132a132a341431054baa186a86543b26532b43240314310a6b8a6324031a2b8b3875386a8b5a3b5a265b873b56343b26532b38742965386928642a581638632a2b886b3b873b832b387a3b6a8b5b873b563b263b372b832b263b372b130b263b063b3727283
private theorem box12112_15_gram471_checked : box12112_15_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram471_run (by decide +kernel)

def box12112_15_gram461 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-137347822306155) box12112_15_gram462 box12112_15_gram471
private theorem box12112_15_gram461_checked : box12112_15_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram461_run box12112_15_gram461_left_eq box12112_15_gram461_right_eq box12112_15_gram462_checked box12112_15_gram471_checked

def box12112_15_gram445 : Tree 12 := .split 1 0x2130 3 6 (39420056558376) box12112_15_gram446 box12112_15_gram461
theorem box12112_15_gram445_checked : box12112_15_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram445_run box12112_15_gram445_left_eq box12112_15_gram445_right_eq box12112_15_gram446_checked box12112_15_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
