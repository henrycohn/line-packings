module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram224_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_10_gram276_run0 : Option (Grid 12) := box12112_10_gram276_run0Rows.map Grid.ofRows
private theorem box12112_10_gram276_run0_eq : (box12112_10_gram224_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_10_gram276_run0 := by decide +kernel

private theorem box12112_10_gram276_run : box12112_10_gram224_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_10_gram276_run0 :=
  box12112_10_gram276_run0_eq

private def box12112_10_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram276_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram276_left : Option (Grid 12) := box12112_10_gram276_leftRows.map Grid.ofRows
private theorem box12112_10_gram276_left_eq : splitChild? row12112Orientation.signs box12112_10_gram276_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram276_left := by decide +kernel

private def box12112_10_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram276_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram276_right : Option (Grid 12) := box12112_10_gram276_rightRows.map Grid.ofRows
private theorem box12112_10_gram276_right_eq : splitChild? row12112Orientation.signs box12112_10_gram276_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram276_right := by decide +kernel

private theorem box12112_10_gram277_run : box12112_10_gram276_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram276_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram276_left

private def box12112_10_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram276_left 0 0 2 3 (51828701687662) false).map Grid.toRows)
private def box12112_10_gram277_left : Option (Grid 12) := box12112_10_gram277_leftRows.map Grid.ofRows
private theorem box12112_10_gram277_left_eq : splitChild? row12112Orientation.signs box12112_10_gram276_left 0 0 2 3 (51828701687662) false = box12112_10_gram277_left := by decide +kernel

private def box12112_10_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram276_left 0 0 2 3 (51828701687662) true).map Grid.toRows)
private def box12112_10_gram277_right : Option (Grid 12) := box12112_10_gram277_rightRows.map Grid.ofRows
private theorem box12112_10_gram277_right_eq : splitChild? row12112Orientation.signs box12112_10_gram276_left 0 0 2 3 (51828701687662) true = box12112_10_gram277_right := by decide +kernel

private def box12112_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram277_left.bind (run row12112Orientation.signs 5 0x72637683865265322130))).map Grid.toRows)
private def box12112_10_gram278_run0 : Option (Grid 12) := box12112_10_gram278_run0Rows.map Grid.ofRows
private theorem box12112_10_gram278_run0_eq : (box12112_10_gram277_left.bind (run row12112Orientation.signs 5 0x72637683865265322130)) = box12112_10_gram278_run0 := by decide +kernel

private theorem box12112_10_gram278_run : box12112_10_gram277_left.bind (run row12112Orientation.signs 5 0x72637683865265322130) = box12112_10_gram278_run0 :=
  box12112_10_gram278_run0_eq

private def box12112_10_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram278_run0 0 0 3 6 (-10570404125121) false).map Grid.toRows)
private def box12112_10_gram278_left : Option (Grid 12) := box12112_10_gram278_leftRows.map Grid.ofRows
private theorem box12112_10_gram278_left_eq : splitChild? row12112Orientation.signs box12112_10_gram278_run0 0 0 3 6 (-10570404125121) false = box12112_10_gram278_left := by decide +kernel

private def box12112_10_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram278_run0 0 0 3 6 (-10570404125121) true).map Grid.toRows)
private def box12112_10_gram278_right : Option (Grid 12) := box12112_10_gram278_rightRows.map Grid.ofRows
private theorem box12112_10_gram278_right_eq : splitChild? row12112Orientation.signs box12112_10_gram278_run0 0 0 3 6 (-10570404125121) true = box12112_10_gram278_right := by decide +kernel

private def box12112_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram278_left.bind (run row12112Orientation.signs 6 0x516265325386768386326132))).map Grid.toRows)
private def box12112_10_gram279_run0 : Option (Grid 12) := box12112_10_gram279_run0Rows.map Grid.ofRows
private theorem box12112_10_gram279_run0_eq : (box12112_10_gram278_left.bind (run row12112Orientation.signs 6 0x516265325386768386326132)) = box12112_10_gram279_run0 := by decide +kernel

private theorem box12112_10_gram279_run : box12112_10_gram278_left.bind (run row12112Orientation.signs 6 0x516265325386768386326132) = box12112_10_gram279_run0 :=
  box12112_10_gram279_run0_eq

private def box12112_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram279_run0 0 0 2 8 (-90697075936856) false).map Grid.toRows)
private def box12112_10_gram279_left : Option (Grid 12) := box12112_10_gram279_leftRows.map Grid.ofRows
private theorem box12112_10_gram279_left_eq : splitChild? row12112Orientation.signs box12112_10_gram279_run0 0 0 2 8 (-90697075936856) false = box12112_10_gram279_left := by decide +kernel

private def box12112_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram279_run0 0 0 2 8 (-90697075936856) true).map Grid.toRows)
private def box12112_10_gram279_right : Option (Grid 12) := box12112_10_gram279_rightRows.map Grid.ofRows
private theorem box12112_10_gram279_right_eq : splitChild? row12112Orientation.signs box12112_10_gram279_run0 0 0 2 8 (-90697075936856) true = box12112_10_gram279_right := by decide +kernel

private def box12112_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram279_left.bind (run row12112Orientation.signs 31 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b263b832b387b873b863b2635163b387b873b863b387b873b173b863b372b2767283))).map Grid.toRows)
private def box12112_10_gram280_run0 : Option (Grid 12) := box12112_10_gram280_run0Rows.map Grid.ofRows
private theorem box12112_10_gram280_run0_eq : (box12112_10_gram279_left.bind (run row12112Orientation.signs 31 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b263b832b387b873b863b2635163b387b873b863b387b873b173b863b372b2767283)) = box12112_10_gram280_run0 := by decide +kernel

private theorem box12112_10_gram280_run : box12112_10_gram279_left.bind (run row12112Orientation.signs 31 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b263b832b387b873b863b2635163b387b873b863b387b873b173b863b372b2767283) = box12112_10_gram280_run0 :=
  box12112_10_gram280_run0_eq

def box12112_10_gram280 : Tree 12 := .close 31 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b263b832b387b873b863b2635163b387b873b863b387b873b173b863b372b2767283
private theorem box12112_10_gram280_checked : box12112_10_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram280_run (by decide +kernel)

private def box12112_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram279_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_10_gram281_run0 : Option (Grid 12) := box12112_10_gram281_run0Rows.map Grid.ofRows
private theorem box12112_10_gram281_run0_eq : (box12112_10_gram279_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_10_gram281_run0 := by decide +kernel

private theorem box12112_10_gram281_run : box12112_10_gram279_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_10_gram281_run0 :=
  box12112_10_gram281_run0_eq

def box12112_10_gram281 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_10_gram281_checked : box12112_10_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram281_run (by decide +kernel)

def box12112_10_gram279 : Tree 12 := .split 6 0x516265325386768386326132 2 8 (-90697075936856) box12112_10_gram280 box12112_10_gram281
private theorem box12112_10_gram279_checked : box12112_10_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram279_run box12112_10_gram279_left_eq box12112_10_gram279_right_eq box12112_10_gram280_checked box12112_10_gram281_checked

private def box12112_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram278_right.bind (run row12112Orientation.signs 29 0xb1a5b563a152b532b13251322130a2b832b7b387a8b57283b873b863b563b263b387b873b173b863538632865186b37676838163516286326132))).map Grid.toRows)
private def box12112_10_gram282_run0 : Option (Grid 12) := box12112_10_gram282_run0Rows.map Grid.ofRows
private theorem box12112_10_gram282_run0_eq : (box12112_10_gram278_right.bind (run row12112Orientation.signs 29 0xb1a5b563a152b532b13251322130a2b832b7b387a8b57283b873b863b563b263b387b873b173b863538632865186b37676838163516286326132)) = box12112_10_gram282_run0 := by decide +kernel

private theorem box12112_10_gram282_run : box12112_10_gram278_right.bind (run row12112Orientation.signs 29 0xb1a5b563a152b532b13251322130a2b832b7b387a8b57283b873b863b563b263b387b873b173b863538632865186b37676838163516286326132) = box12112_10_gram282_run0 :=
  box12112_10_gram282_run0_eq

def box12112_10_gram282 : Tree 12 := .close 29 0xb1a5b563a152b532b13251322130a2b832b7b387a8b57283b873b863b563b263b387b873b173b863538632865186b37676838163516286326132
private theorem box12112_10_gram282_checked : box12112_10_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram282_run (by decide +kernel)

def box12112_10_gram278 : Tree 12 := .split 5 0x72637683865265322130 3 6 (-10570404125121) box12112_10_gram279 box12112_10_gram282
private theorem box12112_10_gram278_checked : box12112_10_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram278_run box12112_10_gram278_left_eq box12112_10_gram278_right_eq box12112_10_gram279_checked box12112_10_gram282_checked

private def box12112_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram277_right.bind (run row12112Orientation.signs 5 0x51205063653260322130))).map Grid.toRows)
private def box12112_10_gram283_run0 : Option (Grid 12) := box12112_10_gram283_run0Rows.map Grid.ofRows
private theorem box12112_10_gram283_run0_eq : (box12112_10_gram277_right.bind (run row12112Orientation.signs 5 0x51205063653260322130)) = box12112_10_gram283_run0 := by decide +kernel

private theorem box12112_10_gram283_run : box12112_10_gram277_right.bind (run row12112Orientation.signs 5 0x51205063653260322130) = box12112_10_gram283_run0 :=
  box12112_10_gram283_run0_eq

private def box12112_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram283_run0 0 0 3 6 (-10570404125121) false).map Grid.toRows)
private def box12112_10_gram283_left : Option (Grid 12) := box12112_10_gram283_leftRows.map Grid.ofRows
private theorem box12112_10_gram283_left_eq : splitChild? row12112Orientation.signs box12112_10_gram283_run0 0 0 3 6 (-10570404125121) false = box12112_10_gram283_left := by decide +kernel

private def box12112_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram283_run0 0 0 3 6 (-10570404125121) true).map Grid.toRows)
private def box12112_10_gram283_right : Option (Grid 12) := box12112_10_gram283_rightRows.map Grid.ofRows
private theorem box12112_10_gram283_right_eq : splitChild? row12112Orientation.signs box12112_10_gram283_run0 0 0 3 6 (-10570404125121) true = box12112_10_gram283_right := by decide +kernel

private def box12112_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram283_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_10_gram284_run0 : Option (Grid 12) := box12112_10_gram284_run0Rows.map Grid.ofRows
private theorem box12112_10_gram284_run0_eq : (box12112_10_gram283_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_10_gram284_run0 := by decide +kernel

private theorem box12112_10_gram284_run : box12112_10_gram283_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_10_gram284_run0 :=
  box12112_10_gram284_run0_eq

private def box12112_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram284_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram284_left : Option (Grid 12) := box12112_10_gram284_leftRows.map Grid.ofRows
private theorem box12112_10_gram284_left_eq : splitChild? row12112Orientation.signs box12112_10_gram284_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram284_left := by decide +kernel

private def box12112_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram284_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram284_right : Option (Grid 12) := box12112_10_gram284_rightRows.map Grid.ofRows
private theorem box12112_10_gram284_right_eq : splitChild? row12112Orientation.signs box12112_10_gram284_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram284_right := by decide +kernel

private theorem box12112_10_gram285_run : box12112_10_gram284_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram284_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram284_left

private def box12112_10_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram284_left 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram285_left : Option (Grid 12) := box12112_10_gram285_leftRows.map Grid.ofRows
private theorem box12112_10_gram285_left_eq : splitChild? row12112Orientation.signs box12112_10_gram284_left 0 0 2 3 (68251275412650) false = box12112_10_gram285_left := by decide +kernel

private def box12112_10_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram284_left 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram285_right : Option (Grid 12) := box12112_10_gram285_rightRows.map Grid.ofRows
private theorem box12112_10_gram285_right_eq : splitChild? row12112Orientation.signs box12112_10_gram284_left 0 0 2 3 (68251275412650) true = box12112_10_gram285_right := by decide +kernel

private def box12112_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram285_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b372b276b16576838632728353825182865265328132613251322130))).map Grid.toRows)
private def box12112_10_gram286_run0 : Option (Grid 12) := box12112_10_gram286_run0Rows.map Grid.ofRows
private theorem box12112_10_gram286_run0_eq : (box12112_10_gram285_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b372b276b16576838632728353825182865265328132613251322130)) = box12112_10_gram286_run0 := by decide +kernel

private def box12112_10_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram286_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_10_gram286_run32 : Option (Grid 12) := box12112_10_gram286_run32Rows.map Grid.ofRows
private theorem box12112_10_gram286_run32_eq : (box12112_10_gram286_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_10_gram286_run32 := by decide +kernel

private theorem box12112_10_gram286_run : box12112_10_gram285_left.bind (run row12112Orientation.signs 47 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b372b276b16576838632728353825182865265328132613251322130) = box12112_10_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b372b276b16576838632728353825182865265328132613251322130 box12112_10_gram286_run0_eq (box12112_10_gram286_run32_eq)

private def box12112_10_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram286_run32 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram286_left : Option (Grid 12) := box12112_10_gram286_leftRows.map Grid.ofRows
private theorem box12112_10_gram286_left_eq : splitChild? row12112Orientation.signs box12112_10_gram286_run32 0 0 3 6 (-22592081055775) false = box12112_10_gram286_left := by decide +kernel

private def box12112_10_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram286_run32 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram286_right : Option (Grid 12) := box12112_10_gram286_rightRows.map Grid.ofRows
private theorem box12112_10_gram286_right_eq : splitChild? row12112Orientation.signs box12112_10_gram286_run32 0 0 3 6 (-22592081055775) true = box12112_10_gram286_right := by decide +kernel

private def box12112_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram286_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a18291826532b132a2b1a251b321b38753869286a8b5b1a5a194b8738673b563b26391826532b132b3875386928676b3b8738673b863b38776b3b873b8636532))).map Grid.toRows)
private def box12112_10_gram287_run0 : Option (Grid 12) := box12112_10_gram287_run0Rows.map Grid.ofRows
private theorem box12112_10_gram287_run0_eq : (box12112_10_gram286_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a18291826532b132a2b1a251b321b38753869286a8b5b1a5a194b8738673b563b26391826532b132b3875386928676b3b8738673b863b38776b3b873b8636532)) = box12112_10_gram287_run0 := by decide +kernel

private def box12112_10_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram287_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a194b563))).map Grid.toRows)
private def box12112_10_gram287_run32 : Option (Grid 12) := box12112_10_gram287_run32Rows.map Grid.ofRows
private theorem box12112_10_gram287_run32_eq : (box12112_10_gram287_run0.bind (run row12112Orientation.signs 4 0x51bab1a5a194b563)) = box12112_10_gram287_run32 := by decide +kernel

private theorem box12112_10_gram287_run : box12112_10_gram286_left.bind (run row12112Orientation.signs 36 0x51bab1a5a194b563a18291826532b132a2b1a251b321b38753869286a8b5b1a5a194b8738673b563b26391826532b132b3875386928676b3b8738673b863b38776b3b873b8636532) = box12112_10_gram287_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5a194b563a18291826532b132a2b1a251b321b38753869286a8b5b1a5a194b8738673b563b26391826532b132b3875386928676b3b8738673b863b38776b3b873b8636532 box12112_10_gram287_run0_eq (box12112_10_gram287_run32_eq)

def box12112_10_gram287 : Tree 12 := .close 36 0x51bab1a5a194b563a18291826532b132a2b1a251b321b38753869286a8b5b1a5a194b8738673b563b26391826532b132b3875386928676b3b8738673b863b38776b3b873b8636532
private theorem box12112_10_gram287_checked : box12112_10_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram286_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram287_run (by decide +kernel)

private def box12112_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram286_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56391826532b1325132b387538692868673b863b26376b386326532))).map Grid.toRows)
private def box12112_10_gram288_run0 : Option (Grid 12) := box12112_10_gram288_run0Rows.map Grid.ofRows
private theorem box12112_10_gram288_run0_eq : (box12112_10_gram286_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56391826532b1325132b387538692868673b863b26376b386326532)) = box12112_10_gram288_run0 := by decide +kernel

private theorem box12112_10_gram288_run : box12112_10_gram286_right.bind (run row12112Orientation.signs 16 0xb1a5a194b56391826532b1325132b387538692868673b863b26376b386326532) = box12112_10_gram288_run0 :=
  box12112_10_gram288_run0_eq

def box12112_10_gram288 : Tree 12 := .close 16 0xb1a5a194b56391826532b1325132b387538692868673b863b26376b386326532
private theorem box12112_10_gram288_checked : box12112_10_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram286_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram288_run (by decide +kernel)

def box12112_10_gram286 : Tree 12 := .split 47 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b263b372b263b372b276b16576838632728353825182865265328132613251322130 3 6 (-22592081055775) box12112_10_gram287 box12112_10_gram288
private theorem box12112_10_gram286_checked : box12112_10_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram286_run box12112_10_gram286_left_eq box12112_10_gram286_right_eq box12112_10_gram287_checked box12112_10_gram288_checked

private def box12112_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram285_right.bind (run row12112Orientation.signs 5 0x92717283b26351322130))).map Grid.toRows)
private def box12112_10_gram289_run0 : Option (Grid 12) := box12112_10_gram289_run0Rows.map Grid.ofRows
private theorem box12112_10_gram289_run0_eq : (box12112_10_gram285_right.bind (run row12112Orientation.signs 5 0x92717283b26351322130)) = box12112_10_gram289_run0 := by decide +kernel

private theorem box12112_10_gram289_run : box12112_10_gram285_right.bind (run row12112Orientation.signs 5 0x92717283b26351322130) = box12112_10_gram289_run0 :=
  box12112_10_gram289_run0_eq

private def box12112_10_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram289_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram289_left : Option (Grid 12) := box12112_10_gram289_leftRows.map Grid.ofRows
private theorem box12112_10_gram289_left_eq : splitChild? row12112Orientation.signs box12112_10_gram289_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram289_left := by decide +kernel

private def box12112_10_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram289_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram289_right : Option (Grid 12) := box12112_10_gram289_rightRows.map Grid.ofRows
private theorem box12112_10_gram289_right_eq : splitChild? row12112Orientation.signs box12112_10_gram289_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram289_right := by decide +kernel

private def box12112_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram289_left.bind (run row12112Orientation.signs 20 0x806386909071918281329021867381737632713270327283726390639362b1628632653261326032))).map Grid.toRows)
private def box12112_10_gram290_run0 : Option (Grid 12) := box12112_10_gram290_run0Rows.map Grid.ofRows
private theorem box12112_10_gram290_run0_eq : (box12112_10_gram289_left.bind (run row12112Orientation.signs 20 0x806386909071918281329021867381737632713270327283726390639362b1628632653261326032)) = box12112_10_gram290_run0 := by decide +kernel

private theorem box12112_10_gram290_run : box12112_10_gram289_left.bind (run row12112Orientation.signs 20 0x806386909071918281329021867381737632713270327283726390639362b1628632653261326032) = box12112_10_gram290_run0 :=
  box12112_10_gram290_run0_eq

private def box12112_10_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram290_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram290_left : Option (Grid 12) := box12112_10_gram290_leftRows.map Grid.ofRows
private theorem box12112_10_gram290_left_eq : splitChild? row12112Orientation.signs box12112_10_gram290_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram290_left := by decide +kernel

private def box12112_10_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram290_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram290_right : Option (Grid 12) := box12112_10_gram290_rightRows.map Grid.ofRows
private theorem box12112_10_gram290_right_eq : splitChild? row12112Orientation.signs box12112_10_gram290_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram290_right := by decide +kernel

private def box12112_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram290_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690))).map Grid.toRows)
private def box12112_10_gram291_run0 : Option (Grid 12) := box12112_10_gram291_run0Rows.map Grid.ofRows
private theorem box12112_10_gram291_run0_eq : (box12112_10_gram290_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690)) = box12112_10_gram291_run0 := by decide +kernel

private theorem box12112_10_gram291_run : box12112_10_gram290_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690) = box12112_10_gram291_run0 :=
  box12112_10_gram291_run0_eq

def box12112_10_gram291 : Tree 12 := .close 12 0x819691868163869292716198928672837183863281328690
private theorem box12112_10_gram291_checked : box12112_10_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram290_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram291_run (by decide +kernel)

private def box12112_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram290_right.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5a194b873b563b263a98291829082b372b17290529271a2519286b276a194768372837183b26380636582538291825182508286328132))).map Grid.toRows)
private def box12112_10_gram292_run0 : Option (Grid 12) := box12112_10_gram292_run0Rows.map Grid.ofRows
private theorem box12112_10_gram292_run0_eq : (box12112_10_gram290_right.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5a194b873b563b263a98291829082b372b17290529271a2519286b276a194768372837183b26380636582538291825182508286328132)) = box12112_10_gram292_run0 := by decide +kernel

private def box12112_10_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram292_run0.bind (run row12112Orientation.signs 1 0xb872))).map Grid.toRows)
private def box12112_10_gram292_run32 : Option (Grid 12) := box12112_10_gram292_run32Rows.map Grid.ofRows
private theorem box12112_10_gram292_run32_eq : (box12112_10_gram292_run0.bind (run row12112Orientation.signs 1 0xb872)) = box12112_10_gram292_run32 := by decide +kernel

private theorem box12112_10_gram292_run : box12112_10_gram290_right.bind (run row12112Orientation.signs 33 0xb872b86272b1b2718690b1a5a194b873b563b263a98291829082b372b17290529271a2519286b276a194768372837183b26380636582538291825182508286328132) = box12112_10_gram292_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb872b86272b1b2718690b1a5a194b873b563b263a98291829082b372b17290529271a2519286b276a194768372837183b26380636582538291825182508286328132 box12112_10_gram292_run0_eq (box12112_10_gram292_run32_eq)

def box12112_10_gram292 : Tree 12 := .close 33 0xb872b86272b1b2718690b1a5a194b873b563b263a98291829082b372b17290529271a2519286b276a194768372837183b26380636582538291825182508286328132
private theorem box12112_10_gram292_checked : box12112_10_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram292_run (by decide +kernel)

def box12112_10_gram290 : Tree 12 := .split 20 0x806386909071918281329021867381737632713270327283726390639362b1628632653261326032 2 8 (-100724403282856) box12112_10_gram291 box12112_10_gram292
private theorem box12112_10_gram290_checked : box12112_10_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram290_run box12112_10_gram290_left_eq box12112_10_gram290_right_eq box12112_10_gram291_checked box12112_10_gram292_checked

private def box12112_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram289_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032))).map Grid.toRows)
private def box12112_10_gram293_run0 : Option (Grid 12) := box12112_10_gram293_run0Rows.map Grid.ofRows
private theorem box12112_10_gram293_run0_eq : (box12112_10_gram289_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032)) = box12112_10_gram293_run0 := by decide +kernel

private theorem box12112_10_gram293_run : box12112_10_gram289_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032) = box12112_10_gram293_run0 :=
  box12112_10_gram293_run0_eq

private def box12112_10_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram293_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram293_left : Option (Grid 12) := box12112_10_gram293_leftRows.map Grid.ofRows
private theorem box12112_10_gram293_left_eq : splitChild? row12112Orientation.signs box12112_10_gram293_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram293_left := by decide +kernel

private def box12112_10_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram293_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram293_right : Option (Grid 12) := box12112_10_gram293_rightRows.map Grid.ofRows
private theorem box12112_10_gram293_right_eq : splitChild? row12112Orientation.signs box12112_10_gram293_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram293_right := by decide +kernel

private def box12112_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram293_left.bind (run row12112Orientation.signs 32 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b263806391829082b3729052a25186909286a194b2638063958291825182b3728632813292719071b276b165867381737632713270325032768372839183538286328132))).map Grid.toRows)
private def box12112_10_gram294_run0 : Option (Grid 12) := box12112_10_gram294_run0Rows.map Grid.ofRows
private theorem box12112_10_gram294_run0_eq : (box12112_10_gram293_left.bind (run row12112Orientation.signs 32 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b263806391829082b3729052a25186909286a194b2638063958291825182b3728632813292719071b276b165867381737632713270325032768372839183538286328132)) = box12112_10_gram294_run0 := by decide +kernel

private def box12112_10_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram294_run0.bind (run row12112Orientation.signs 21 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b2638063))).map Grid.toRows)
private def box12112_10_gram294_run32 : Option (Grid 12) := box12112_10_gram294_run32Rows.map Grid.ofRows
private theorem box12112_10_gram294_run32_eq : (box12112_10_gram294_run0.bind (run row12112Orientation.signs 21 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b2638063)) = box12112_10_gram294_run32 := by decide +kernel

private theorem box12112_10_gram294_run : box12112_10_gram293_left.bind (run row12112Orientation.signs 53 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b263806391829082b3729052a25186909286a194b2638063958291825182b3728632813292719071b276b165867381737632713270325032768372839183538286328132) = box12112_10_gram294_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b263806391829082b3729052a25186909286a194b2638063958291825182b3728632813292719071b276b165867381737632713270325032768372839183538286328132 box12112_10_gram294_run0_eq (box12112_10_gram294_run32_eq)

def box12112_10_gram294 : Tree 12 := .close 53 0x318771b681969186b1a5a19476837183b5638163a9826582b372b172a251a82186906198a194b263806391829082b3729052a25186909286a194b2638063958291825182b3728632813292719071b276b165867381737632713270325032768372839183538286328132
private theorem box12112_10_gram294_checked : box12112_10_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram294_run (by decide +kernel)

private def box12112_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram293_right.bind (run row12112Orientation.signs 19 0x72b1b271b1a5b563b263b372b172b276b165a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_10_gram295_run0 : Option (Grid 12) := box12112_10_gram295_run0Rows.map Grid.ofRows
private theorem box12112_10_gram295_run0_eq : (box12112_10_gram293_right.bind (run row12112Orientation.signs 19 0x72b1b271b1a5b563b263b372b172b276b165a194768372837183658253829182518286328132)) = box12112_10_gram295_run0 := by decide +kernel

private theorem box12112_10_gram295_run : box12112_10_gram293_right.bind (run row12112Orientation.signs 19 0x72b1b271b1a5b563b263b372b172b276b165a194768372837183658253829182518286328132) = box12112_10_gram295_run0 :=
  box12112_10_gram295_run0_eq

def box12112_10_gram295 : Tree 12 := .close 19 0x72b1b271b1a5b563b263b372b172b276b165a194768372837183658253829182518286328132
private theorem box12112_10_gram295_checked : box12112_10_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram295_run (by decide +kernel)

def box12112_10_gram293 : Tree 12 := .split 8 0x90217263906393628652653261326032 2 8 (-100724403282856) box12112_10_gram294 box12112_10_gram295
private theorem box12112_10_gram293_checked : box12112_10_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram293_run box12112_10_gram293_left_eq box12112_10_gram293_right_eq box12112_10_gram294_checked box12112_10_gram295_checked

def box12112_10_gram289 : Tree 12 := .split 5 0x92717283b26351322130 3 6 (-22592081055775) box12112_10_gram290 box12112_10_gram293
private theorem box12112_10_gram289_checked : box12112_10_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram289_run box12112_10_gram289_left_eq box12112_10_gram289_right_eq box12112_10_gram290_checked box12112_10_gram293_checked

def box12112_10_gram285 : Tree 12 := .split 0 0x0 2 3 (68251275412650) box12112_10_gram286 box12112_10_gram289
private theorem box12112_10_gram285_checked : box12112_10_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram285_run box12112_10_gram285_left_eq box12112_10_gram285_right_eq box12112_10_gram286_checked box12112_10_gram289_checked

private def box12112_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram284_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_10_gram296_run0 : Option (Grid 12) := box12112_10_gram296_run0Rows.map Grid.ofRows
private theorem box12112_10_gram296_run0_eq : (box12112_10_gram284_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_10_gram296_run0 := by decide +kernel

private theorem box12112_10_gram296_run : box12112_10_gram284_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_10_gram296_run0 :=
  box12112_10_gram296_run0_eq

private def box12112_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram296_run0 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram296_left : Option (Grid 12) := box12112_10_gram296_leftRows.map Grid.ofRows
private theorem box12112_10_gram296_left_eq : splitChild? row12112Orientation.signs box12112_10_gram296_run0 0 0 2 3 (68251275412650) false = box12112_10_gram296_left := by decide +kernel

private def box12112_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram296_run0 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram296_right : Option (Grid 12) := box12112_10_gram296_rightRows.map Grid.ofRows
private theorem box12112_10_gram296_right_eq : splitChild? row12112Orientation.signs box12112_10_gram296_run0 0 0 2 3 (68251275412650) true = box12112_10_gram296_right := by decide +kernel

private def box12112_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram296_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132))).map Grid.toRows)
private def box12112_10_gram297_run0 : Option (Grid 12) := box12112_10_gram297_run0Rows.map Grid.ofRows
private theorem box12112_10_gram297_run0_eq : (box12112_10_gram296_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132)) = box12112_10_gram297_run0 := by decide +kernel

private theorem box12112_10_gram297_run : box12112_10_gram296_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132) = box12112_10_gram297_run0 :=
  box12112_10_gram297_run0_eq

def box12112_10_gram297 : Tree 12 := .close 10 0x4321439842859362846142109286863281326132
private theorem box12112_10_gram297_checked : box12112_10_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram297_run (by decide +kernel)

private def box12112_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram296_right.bind (run row12112Orientation.signs 32 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3724210b27676837283b2638632813260322130))).map Grid.toRows)
private def box12112_10_gram298_run0 : Option (Grid 12) := box12112_10_gram298_run0Rows.map Grid.ofRows
private theorem box12112_10_gram298_run0_eq : (box12112_10_gram296_right.bind (run row12112Orientation.signs 32 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3724210b27676837283b2638632813260322130)) = box12112_10_gram298_run0 := by decide +kernel

private def box12112_10_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram298_run0.bind (run row12112Orientation.signs 17 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263))).map Grid.toRows)
private def box12112_10_gram298_run32 : Option (Grid 12) := box12112_10_gram298_run32Rows.map Grid.ofRows
private theorem box12112_10_gram298_run32_eq : (box12112_10_gram298_run0.bind (run row12112Orientation.signs 17 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263)) = box12112_10_gram298_run32 := by decide +kernel

private theorem box12112_10_gram298_run : box12112_10_gram296_right.bind (run row12112Orientation.signs 49 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3724210b27676837283b2638632813260322130) = box12112_10_gram298_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3724210b27676837283b2638632813260322130 box12112_10_gram298_run0_eq (box12112_10_gram298_run32_eq)

private def box12112_10_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram298_run32 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram298_left : Option (Grid 12) := box12112_10_gram298_leftRows.map Grid.ofRows
private theorem box12112_10_gram298_left_eq : splitChild? row12112Orientation.signs box12112_10_gram298_run32 0 0 3 6 (-22592081055775) false = box12112_10_gram298_left := by decide +kernel

private def box12112_10_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram298_run32 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram298_right : Option (Grid 12) := box12112_10_gram298_rightRows.map Grid.ofRows
private theorem box12112_10_gram298_right_eq : splitChild? row12112Orientation.signs box12112_10_gram298_run32 0 0 3 6 (-22592081055775) true = box12112_10_gram298_right := by decide +kernel

private def box12112_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram298_left.bind (run row12112Orientation.signs 9 0x9184918284214296928686b3b87392716480))).map Grid.toRows)
private def box12112_10_gram299_run0 : Option (Grid 12) := box12112_10_gram299_run0Rows.map Grid.ofRows
private theorem box12112_10_gram299_run0_eq : (box12112_10_gram298_left.bind (run row12112Orientation.signs 9 0x9184918284214296928686b3b87392716480)) = box12112_10_gram299_run0 := by decide +kernel

private theorem box12112_10_gram299_run : box12112_10_gram298_left.bind (run row12112Orientation.signs 9 0x9184918284214296928686b3b87392716480) = box12112_10_gram299_run0 :=
  box12112_10_gram299_run0_eq

def box12112_10_gram299 : Tree 12 := .close 9 0x9184918284214296928686b3b87392716480
private theorem box12112_10_gram299_checked : box12112_10_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram299_run (by decide +kernel)

private def box12112_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram298_right.bind (run row12112Orientation.signs 9 0x918491828421429692868673863292716480))).map Grid.toRows)
private def box12112_10_gram300_run0 : Option (Grid 12) := box12112_10_gram300_run0Rows.map Grid.ofRows
private theorem box12112_10_gram300_run0_eq : (box12112_10_gram298_right.bind (run row12112Orientation.signs 9 0x918491828421429692868673863292716480)) = box12112_10_gram300_run0 := by decide +kernel

private theorem box12112_10_gram300_run : box12112_10_gram298_right.bind (run row12112Orientation.signs 9 0x918491828421429692868673863292716480) = box12112_10_gram300_run0 :=
  box12112_10_gram300_run0_eq

def box12112_10_gram300 : Tree 12 := .close 9 0x918491828421429692868673863292716480
private theorem box12112_10_gram300_checked : box12112_10_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram300_run (by decide +kernel)

def box12112_10_gram298 : Tree 12 := .split 49 0xb38776b3b8738063b832b38786b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3724210b27676837283b2638632813260322130 3 6 (-22592081055775) box12112_10_gram299 box12112_10_gram300
private theorem box12112_10_gram298_checked : box12112_10_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram296_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram298_run box12112_10_gram298_left_eq box12112_10_gram298_right_eq box12112_10_gram299_checked box12112_10_gram300_checked

def box12112_10_gram296 : Tree 12 := .split 1 0x8652 2 3 (68251275412650) box12112_10_gram297 box12112_10_gram298
private theorem box12112_10_gram296_checked : box12112_10_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram296_run box12112_10_gram296_left_eq box12112_10_gram296_right_eq box12112_10_gram297_checked box12112_10_gram298_checked

def box12112_10_gram284 : Tree 12 := .split 1 0x7263 2 8 (-89047139133546) box12112_10_gram285 box12112_10_gram296
private theorem box12112_10_gram284_checked : box12112_10_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram283_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram284_run box12112_10_gram284_left_eq box12112_10_gram284_right_eq box12112_10_gram285_checked box12112_10_gram296_checked

private def box12112_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram283_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_10_gram301_run0 : Option (Grid 12) := box12112_10_gram301_run0Rows.map Grid.ofRows
private theorem box12112_10_gram301_run0_eq : (box12112_10_gram283_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_10_gram301_run0 := by decide +kernel

private theorem box12112_10_gram301_run : box12112_10_gram283_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_10_gram301_run0 :=
  box12112_10_gram301_run0_eq

private def box12112_10_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram301_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram301_left : Option (Grid 12) := box12112_10_gram301_leftRows.map Grid.ofRows
private theorem box12112_10_gram301_left_eq : splitChild? row12112Orientation.signs box12112_10_gram301_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram301_left := by decide +kernel

private def box12112_10_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram301_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram301_right : Option (Grid 12) := box12112_10_gram301_rightRows.map Grid.ofRows
private theorem box12112_10_gram301_right_eq : splitChild? row12112Orientation.signs box12112_10_gram301_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram301_right := by decide +kernel

private theorem box12112_10_gram302_run : box12112_10_gram301_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram301_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram301_left

private def box12112_10_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram301_left 0 0 2 3 (68251275412650) false).map Grid.toRows)
private def box12112_10_gram302_left : Option (Grid 12) := box12112_10_gram302_leftRows.map Grid.ofRows
private theorem box12112_10_gram302_left_eq : splitChild? row12112Orientation.signs box12112_10_gram301_left 0 0 2 3 (68251275412650) false = box12112_10_gram302_left := by decide +kernel

private def box12112_10_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram301_left 0 0 2 3 (68251275412650) true).map Grid.toRows)
private def box12112_10_gram302_right : Option (Grid 12) := box12112_10_gram302_rightRows.map Grid.ofRows
private theorem box12112_10_gram302_right_eq : splitChild? row12112Orientation.signs box12112_10_gram301_left 0 0 2 3 (68251275412650) true = box12112_10_gram302_right := by decide +kernel

private def box12112_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram302_left.bind (run row12112Orientation.signs 32 0x82b682b3b873b273b321b387b1a5b873b563b263b8326532b1325132b3875386b873b863b263b37265325386b263b372b162863265327283b263726353828652653261322130))).map Grid.toRows)
private def box12112_10_gram303_run0 : Option (Grid 12) := box12112_10_gram303_run0Rows.map Grid.ofRows
private theorem box12112_10_gram303_run0_eq : (box12112_10_gram302_left.bind (run row12112Orientation.signs 32 0x82b682b3b873b273b321b387b1a5b873b563b263b8326532b1325132b3875386b873b863b263b37265325386b263b372b162863265327283b263726353828652653261322130)) = box12112_10_gram303_run0 := by decide +kernel

private def box12112_10_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram303_run0.bind (run row12112Orientation.signs 3 0x82b682b3b873))).map Grid.toRows)
private def box12112_10_gram303_run32 : Option (Grid 12) := box12112_10_gram303_run32Rows.map Grid.ofRows
private theorem box12112_10_gram303_run32_eq : (box12112_10_gram303_run0.bind (run row12112Orientation.signs 3 0x82b682b3b873)) = box12112_10_gram303_run32 := by decide +kernel

private theorem box12112_10_gram303_run : box12112_10_gram302_left.bind (run row12112Orientation.signs 35 0x82b682b3b873b273b321b387b1a5b873b563b263b8326532b1325132b3875386b873b863b263b37265325386b263b372b162863265327283b263726353828652653261322130) = box12112_10_gram303_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x82b682b3b873b273b321b387b1a5b873b563b263b8326532b1325132b3875386b873b863b263b37265325386b263b372b162863265327283b263726353828652653261322130 box12112_10_gram303_run0_eq (box12112_10_gram303_run32_eq)

def box12112_10_gram303 : Tree 12 := .close 35 0x82b682b3b873b273b321b387b1a5b873b563b263b8326532b1325132b3875386b873b863b263b37265325386b263b372b162863265327283b263726353828652653261322130
private theorem box12112_10_gram303_checked : box12112_10_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram303_run (by decide +kernel)

private def box12112_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram302_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130))).map Grid.toRows)
private def box12112_10_gram304_run0 : Option (Grid 12) := box12112_10_gram304_run0Rows.map Grid.ofRows
private theorem box12112_10_gram304_run0_eq : (box12112_10_gram302_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130)) = box12112_10_gram304_run0 := by decide +kernel

private theorem box12112_10_gram304_run : box12112_10_gram302_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130) = box12112_10_gram304_run0 :=
  box12112_10_gram304_run0_eq

private def box12112_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram304_run0 0 0 3 6 (1451272805532) false).map Grid.toRows)
private def box12112_10_gram304_left : Option (Grid 12) := box12112_10_gram304_leftRows.map Grid.ofRows
private theorem box12112_10_gram304_left_eq : splitChild? row12112Orientation.signs box12112_10_gram304_run0 0 0 3 6 (1451272805532) false = box12112_10_gram304_left := by decide +kernel

private def box12112_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram304_run0 0 0 3 6 (1451272805532) true).map Grid.toRows)
private def box12112_10_gram304_right : Option (Grid 12) := box12112_10_gram304_rightRows.map Grid.ofRows
private theorem box12112_10_gram304_right_eq : splitChild? row12112Orientation.signs box12112_10_gram304_run0 0 0 3 6 (1451272805532) true = box12112_10_gram304_right := by decide +kernel

private def box12112_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram304_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b26390639362653261326032))).map Grid.toRows)
private def box12112_10_gram305_run0 : Option (Grid 12) := box12112_10_gram305_run0Rows.map Grid.ofRows
private theorem box12112_10_gram305_run0_eq : (box12112_10_gram304_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b26390639362653261326032)) = box12112_10_gram305_run0 := by decide +kernel

private theorem box12112_10_gram305_run : box12112_10_gram304_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b26390639362653261326032) = box12112_10_gram305_run0 :=
  box12112_10_gram305_run0_eq

private def box12112_10_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram305_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram305_left : Option (Grid 12) := box12112_10_gram305_leftRows.map Grid.ofRows
private theorem box12112_10_gram305_left_eq : splitChild? row12112Orientation.signs box12112_10_gram305_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram305_left := by decide +kernel

private def box12112_10_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram305_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram305_right : Option (Grid 12) := box12112_10_gram305_rightRows.map Grid.ofRows
private theorem box12112_10_gram305_right_eq : splitChild? row12112Orientation.signs box12112_10_gram305_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram305_right := by decide +kernel

private def box12112_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram305_left.bind (run row12112Orientation.signs 17 0x217371b272b1b271b1a5a19472837183b5636582538291825182b372b17286328132))).map Grid.toRows)
private def box12112_10_gram306_run0 : Option (Grid 12) := box12112_10_gram306_run0Rows.map Grid.ofRows
private theorem box12112_10_gram306_run0_eq : (box12112_10_gram305_left.bind (run row12112Orientation.signs 17 0x217371b272b1b271b1a5a19472837183b5636582538291825182b372b17286328132)) = box12112_10_gram306_run0 := by decide +kernel

private theorem box12112_10_gram306_run : box12112_10_gram305_left.bind (run row12112Orientation.signs 17 0x217371b272b1b271b1a5a19472837183b5636582538291825182b372b17286328132) = box12112_10_gram306_run0 :=
  box12112_10_gram306_run0_eq

def box12112_10_gram306 : Tree 12 := .close 17 0x217371b272b1b271b1a5a19472837183b5636582538291825182b372b17286328132
private theorem box12112_10_gram306_checked : box12112_10_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram306_run (by decide +kernel)

private def box12112_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram305_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563538291825182b3728132))).map Grid.toRows)
private def box12112_10_gram307_run0 : Option (Grid 12) := box12112_10_gram307_run0Rows.map Grid.ofRows
private theorem box12112_10_gram307_run0_eq : (box12112_10_gram305_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563538291825182b3728132)) = box12112_10_gram307_run0 := by decide +kernel

private theorem box12112_10_gram307_run : box12112_10_gram305_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563538291825182b3728132) = box12112_10_gram307_run0 :=
  box12112_10_gram307_run0_eq

def box12112_10_gram307 : Tree 12 := .close 11 0x21b7b1a5a19472837183b563538291825182b3728132
private theorem box12112_10_gram307_checked : box12112_10_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram307_run (by decide +kernel)

def box12112_10_gram305 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b26390639362653261326032 2 8 (-100724403282856) box12112_10_gram306 box12112_10_gram307
private theorem box12112_10_gram305_checked : box12112_10_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram305_run box12112_10_gram305_left_eq box12112_10_gram305_right_eq box12112_10_gram306_checked box12112_10_gram307_checked

private def box12112_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram304_right.bind (run row12112Orientation.signs 22 0xb263b372b263b37281737132728372637683869090717063902176839183b2639362b1629062653261326032))).map Grid.toRows)
private def box12112_10_gram308_run0 : Option (Grid 12) := box12112_10_gram308_run0Rows.map Grid.ofRows
private theorem box12112_10_gram308_run0_eq : (box12112_10_gram304_right.bind (run row12112Orientation.signs 22 0xb263b372b263b37281737132728372637683869090717063902176839183b2639362b1629062653261326032)) = box12112_10_gram308_run0 := by decide +kernel

private theorem box12112_10_gram308_run : box12112_10_gram304_right.bind (run row12112Orientation.signs 22 0xb263b372b263b37281737132728372637683869090717063902176839183b2639362b1629062653261326032) = box12112_10_gram308_run0 :=
  box12112_10_gram308_run0_eq

private def box12112_10_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram308_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram308_left : Option (Grid 12) := box12112_10_gram308_leftRows.map Grid.ofRows
private theorem box12112_10_gram308_left_eq : splitChild? row12112Orientation.signs box12112_10_gram308_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram308_left := by decide +kernel

private def box12112_10_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram308_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram308_right : Option (Grid 12) := box12112_10_gram308_rightRows.map Grid.ofRows
private theorem box12112_10_gram308_right_eq : splitChild? row12112Orientation.signs box12112_10_gram308_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram308_right := by decide +kernel

private def box12112_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram308_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_10_gram309_run0 : Option (Grid 12) := box12112_10_gram309_run0Rows.map Grid.ofRows
private theorem box12112_10_gram309_run0_eq : (box12112_10_gram308_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132)) = box12112_10_gram309_run0 := by decide +kernel

private theorem box12112_10_gram309_run : box12112_10_gram308_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132) = box12112_10_gram309_run0 :=
  box12112_10_gram309_run0_eq

def box12112_10_gram309 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132
private theorem box12112_10_gram309_checked : box12112_10_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram309_run (by decide +kernel)

private def box12112_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram308_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b56391825182b3728132))).map Grid.toRows)
private def box12112_10_gram310_run0 : Option (Grid 12) := box12112_10_gram310_run0Rows.map Grid.ofRows
private theorem box12112_10_gram310_run0_eq : (box12112_10_gram308_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b56391825182b3728132)) = box12112_10_gram310_run0 := by decide +kernel

private theorem box12112_10_gram310_run : box12112_10_gram308_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b56391825182b3728132) = box12112_10_gram310_run0 :=
  box12112_10_gram310_run0_eq

def box12112_10_gram310 : Tree 12 := .close 10 0x21b7b1a5a19472837183b56391825182b3728132
private theorem box12112_10_gram310_checked : box12112_10_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram310_run (by decide +kernel)

def box12112_10_gram308 : Tree 12 := .split 22 0xb263b372b263b37281737132728372637683869090717063902176839183b2639362b1629062653261326032 2 8 (-100724403282856) box12112_10_gram309 box12112_10_gram310
private theorem box12112_10_gram308_checked : box12112_10_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram308_run box12112_10_gram308_left_eq box12112_10_gram308_right_eq box12112_10_gram309_checked box12112_10_gram310_checked

def box12112_10_gram304 : Tree 12 := .split 6 0x927172838652813251322130 3 6 (1451272805532) box12112_10_gram305 box12112_10_gram308
private theorem box12112_10_gram304_checked : box12112_10_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram304_run box12112_10_gram304_left_eq box12112_10_gram304_right_eq box12112_10_gram305_checked box12112_10_gram308_checked

def box12112_10_gram302 : Tree 12 := .split 0 0x0 2 3 (68251275412650) box12112_10_gram303 box12112_10_gram304
private theorem box12112_10_gram302_checked : box12112_10_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram302_run box12112_10_gram302_left_eq box12112_10_gram302_right_eq box12112_10_gram303_checked box12112_10_gram304_checked

private def box12112_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram301_right.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b832653251327081a2b8b3875386a8b5b873b863b563b26381638063b387b873b8636130b387b873b863b387b873b86365325386b376768365826082a052863286528132))).map Grid.toRows)
private def box12112_10_gram311_run0 : Option (Grid 12) := box12112_10_gram311_run0Rows.map Grid.ofRows
private theorem box12112_10_gram311_run0_eq : (box12112_10_gram301_right.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b832653251327081a2b8b3875386a8b5b873b863b563b26381638063b387b873b8636130b387b873b863b387b873b86365325386b376768365826082a052863286528132)) = box12112_10_gram311_run0 := by decide +kernel

private def box12112_10_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram311_run0.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b8326532))).map Grid.toRows)
private def box12112_10_gram311_run32 : Option (Grid 12) := box12112_10_gram311_run32Rows.map Grid.ofRows
private theorem box12112_10_gram311_run32_eq : (box12112_10_gram311_run0.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b8326532)) = box12112_10_gram311_run32 := by decide +kernel

private theorem box12112_10_gram311_run : box12112_10_gram301_right.bind (run row12112Orientation.signs 64 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b832653251327081a2b8b3875386a8b5b873b863b563b26381638063b387b873b8636130b387b873b863b387b873b86365325386b376768365826082a052863286528132) = box12112_10_gram311_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b832653251327081a2b8b3875386a8b5b873b863b563b26381638063b387b873b8636130b387b873b863b387b873b86365325386b376768365826082a052863286528132 box12112_10_gram311_run0_eq (box12112_10_gram311_run32_eq)

def box12112_10_gram311 : Tree 12 := .close 64 0x61a4a194a6b3a65391826182a152653281322130a310a2b832b8a0b8b38753869286a086a8b586b382b3b873b073b563b263b0638063a6826082a152b832653251327081a2b8b3875386a8b5b873b863b563b26381638063b387b873b8636130b387b873b863b387b873b86365325386b376768365826082a052863286528132
private theorem box12112_10_gram311_checked : box12112_10_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram311_run (by decide +kernel)

def box12112_10_gram301 : Tree 12 := .split 1 0x6532 2 8 (-89047139133546) box12112_10_gram302 box12112_10_gram311
private theorem box12112_10_gram301_checked : box12112_10_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram301_run box12112_10_gram301_left_eq box12112_10_gram301_right_eq box12112_10_gram302_checked box12112_10_gram311_checked

def box12112_10_gram283 : Tree 12 := .split 5 0x51205063653260322130 3 6 (-10570404125121) box12112_10_gram284 box12112_10_gram301
private theorem box12112_10_gram283_checked : box12112_10_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram283_run box12112_10_gram283_left_eq box12112_10_gram283_right_eq box12112_10_gram284_checked box12112_10_gram301_checked

def box12112_10_gram277 : Tree 12 := .split 0 0x0 2 3 (51828701687662) box12112_10_gram278 box12112_10_gram283
private theorem box12112_10_gram277_checked : box12112_10_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram277_run box12112_10_gram277_left_eq box12112_10_gram277_right_eq box12112_10_gram278_checked box12112_10_gram283_checked

private def box12112_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram276_right.bind (run row12112Orientation.signs 4 0x3286865265324285))).map Grid.toRows)
private def box12112_10_gram312_run0 : Option (Grid 12) := box12112_10_gram312_run0Rows.map Grid.ofRows
private theorem box12112_10_gram312_run0_eq : (box12112_10_gram276_right.bind (run row12112Orientation.signs 4 0x3286865265324285)) = box12112_10_gram312_run0 := by decide +kernel

private theorem box12112_10_gram312_run : box12112_10_gram276_right.bind (run row12112Orientation.signs 4 0x3286865265324285) = box12112_10_gram312_run0 :=
  box12112_10_gram312_run0_eq

private def box12112_10_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram312_run0 0 0 2 3 (53520328416864) false).map Grid.toRows)
private def box12112_10_gram312_left : Option (Grid 12) := box12112_10_gram312_leftRows.map Grid.ofRows
private theorem box12112_10_gram312_left_eq : splitChild? row12112Orientation.signs box12112_10_gram312_run0 0 0 2 3 (53520328416864) false = box12112_10_gram312_left := by decide +kernel

private def box12112_10_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram312_run0 0 0 2 3 (53520328416864) true).map Grid.toRows)
private def box12112_10_gram312_right : Option (Grid 12) := box12112_10_gram312_rightRows.map Grid.ofRows
private theorem box12112_10_gram312_right_eq : splitChild? row12112Orientation.signs box12112_10_gram312_run0 0 0 2 3 (53520328416864) true = box12112_10_gram312_right := by decide +kernel

private def box12112_10_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram312_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_10_gram313_run0 : Option (Grid 12) := box12112_10_gram313_run0Rows.map Grid.ofRows
private theorem box12112_10_gram313_run0_eq : (box12112_10_gram312_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_10_gram313_run0 := by decide +kernel

private theorem box12112_10_gram313_run : box12112_10_gram312_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_10_gram313_run0 :=
  box12112_10_gram313_run0_eq

def box12112_10_gram313 : Tree 12 := .close 1 0x8632
private theorem box12112_10_gram313_checked : box12112_10_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram313_run (by decide +kernel)

private def box12112_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram312_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_10_gram314_run0 : Option (Grid 12) := box12112_10_gram314_run0Rows.map Grid.ofRows
private theorem box12112_10_gram314_run0_eq : (box12112_10_gram312_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_10_gram314_run0 := by decide +kernel

private theorem box12112_10_gram314_run : box12112_10_gram312_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_10_gram314_run0 :=
  box12112_10_gram314_run0_eq

def box12112_10_gram314 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_10_gram314_checked : box12112_10_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram314_run (by decide +kernel)

def box12112_10_gram312 : Tree 12 := .split 4 0x3286865265324285 2 3 (53520328416864) box12112_10_gram313 box12112_10_gram314
private theorem box12112_10_gram312_checked : box12112_10_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram312_run box12112_10_gram312_left_eq box12112_10_gram312_right_eq box12112_10_gram313_checked box12112_10_gram314_checked

def box12112_10_gram276 : Tree 12 := .split 1 0x6130 2 8 (-65692610834926) box12112_10_gram277 box12112_10_gram312
theorem box12112_10_gram276_checked : box12112_10_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram276_run box12112_10_gram276_left_eq box12112_10_gram276_right_eq box12112_10_gram277_checked box12112_10_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
