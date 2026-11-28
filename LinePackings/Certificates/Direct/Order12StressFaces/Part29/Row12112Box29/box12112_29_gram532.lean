module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram531_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_29_gram532_run0 : Option (Grid 12) := box12112_29_gram532_run0Rows.map Grid.ofRows
private theorem box12112_29_gram532_run0_eq : (box12112_29_gram531_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_29_gram532_run0 := by decide +kernel

private theorem box12112_29_gram532_run : box12112_29_gram531_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_29_gram532_run0 :=
  box12112_29_gram532_run0_eq

private def box12112_29_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram532_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram532_left : Option (Grid 12) := box12112_29_gram532_leftRows.map Grid.ofRows
private theorem box12112_29_gram532_left_eq : splitChild? row12112Orientation.signs box12112_29_gram532_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram532_left := by decide +kernel

private def box12112_29_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram532_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram532_right : Option (Grid 12) := box12112_29_gram532_rightRows.map Grid.ofRows
private theorem box12112_29_gram532_right_eq : splitChild? row12112Orientation.signs box12112_29_gram532_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram532_right := by decide +kernel

private theorem box12112_29_gram533_run : box12112_29_gram532_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram532_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram532_left

private def box12112_29_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram532_left 0 0 2 3 (76656288084196) false).map Grid.toRows)
private def box12112_29_gram533_left : Option (Grid 12) := box12112_29_gram533_leftRows.map Grid.ofRows
private theorem box12112_29_gram533_left_eq : splitChild? row12112Orientation.signs box12112_29_gram532_left 0 0 2 3 (76656288084196) false = box12112_29_gram533_left := by decide +kernel

private def box12112_29_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram532_left 0 0 2 3 (76656288084196) true).map Grid.toRows)
private def box12112_29_gram533_right : Option (Grid 12) := box12112_29_gram533_rightRows.map Grid.ofRows
private theorem box12112_29_gram533_right_eq : splitChild? row12112Orientation.signs box12112_29_gram532_left 0 0 2 3 (76656288084196) true = box12112_29_gram533_right := by decide +kernel

private def box12112_29_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram533_left.bind (run row12112Orientation.signs 5 0x51325162653261322130))).map Grid.toRows)
private def box12112_29_gram534_run0 : Option (Grid 12) := box12112_29_gram534_run0Rows.map Grid.ofRows
private theorem box12112_29_gram534_run0_eq : (box12112_29_gram533_left.bind (run row12112Orientation.signs 5 0x51325162653261322130)) = box12112_29_gram534_run0 := by decide +kernel

private theorem box12112_29_gram534_run : box12112_29_gram533_left.bind (run row12112Orientation.signs 5 0x51325162653261322130) = box12112_29_gram534_run0 :=
  box12112_29_gram534_run0_eq

private def box12112_29_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram534_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram534_left : Option (Grid 12) := box12112_29_gram534_leftRows.map Grid.ofRows
private theorem box12112_29_gram534_left_eq : splitChild? row12112Orientation.signs box12112_29_gram534_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram534_left := by decide +kernel

private def box12112_29_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram534_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram534_right : Option (Grid 12) := box12112_29_gram534_rightRows.map Grid.ofRows
private theorem box12112_29_gram534_right_eq : splitChild? row12112Orientation.signs box12112_29_gram534_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram534_right := by decide +kernel

private def box12112_29_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram534_left.bind (run row12112Orientation.signs 6 0x867381737632713272837263))).map Grid.toRows)
private def box12112_29_gram535_run0 : Option (Grid 12) := box12112_29_gram535_run0Rows.map Grid.ofRows
private theorem box12112_29_gram535_run0_eq : (box12112_29_gram534_left.bind (run row12112Orientation.signs 6 0x867381737632713272837263)) = box12112_29_gram535_run0 := by decide +kernel

private theorem box12112_29_gram535_run : box12112_29_gram534_left.bind (run row12112Orientation.signs 6 0x867381737632713272837263) = box12112_29_gram535_run0 :=
  box12112_29_gram535_run0_eq

private def box12112_29_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram535_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram535_left : Option (Grid 12) := box12112_29_gram535_leftRows.map Grid.ofRows
private theorem box12112_29_gram535_left_eq : splitChild? row12112Orientation.signs box12112_29_gram535_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram535_left := by decide +kernel

private def box12112_29_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram535_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram535_right : Option (Grid 12) := box12112_29_gram535_rightRows.map Grid.ofRows
private theorem box12112_29_gram535_right_eq : splitChild? row12112Orientation.signs box12112_29_gram535_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram535_right := by decide +kernel

private def box12112_29_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram535_left.bind (run row12112Orientation.signs 3 0x817371327283))).map Grid.toRows)
private def box12112_29_gram536_run0 : Option (Grid 12) := box12112_29_gram536_run0Rows.map Grid.ofRows
private theorem box12112_29_gram536_run0_eq : (box12112_29_gram535_left.bind (run row12112Orientation.signs 3 0x817371327283)) = box12112_29_gram536_run0 := by decide +kernel

private theorem box12112_29_gram536_run : box12112_29_gram535_left.bind (run row12112Orientation.signs 3 0x817371327283) = box12112_29_gram536_run0 :=
  box12112_29_gram536_run0_eq

private def box12112_29_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram536_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram536_left : Option (Grid 12) := box12112_29_gram536_leftRows.map Grid.ofRows
private theorem box12112_29_gram536_left_eq : splitChild? row12112Orientation.signs box12112_29_gram536_run0 0 0 2 3 (68768094180803) false = box12112_29_gram536_left := by decide +kernel

private def box12112_29_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram536_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram536_right : Option (Grid 12) := box12112_29_gram536_rightRows.map Grid.ofRows
private theorem box12112_29_gram536_right_eq : splitChild? row12112Orientation.signs box12112_29_gram536_run0 0 0 2 3 (68768094180803) true = box12112_29_gram536_right := by decide +kernel

private def box12112_29_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram536_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b3729271a251a194b2639182b372653271329286b276b16576837283538251828632813251322130))).map Grid.toRows)
private def box12112_29_gram537_run0 : Option (Grid 12) := box12112_29_gram537_run0Rows.map Grid.ofRows
private theorem box12112_29_gram537_run0_eq : (box12112_29_gram536_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b3729271a251a194b2639182b372653271329286b276b16576837283538251828632813251322130)) = box12112_29_gram537_run0 := by decide +kernel

private theorem box12112_29_gram537_run : box12112_29_gram536_left.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b3729271a251a194b2639182b372653271329286b276b16576837283538251828632813251322130) = box12112_29_gram537_run0 :=
  box12112_29_gram537_run0_eq

def box12112_29_gram537 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a982b3729271a251a194b2639182b372653271329286b276b16576837283538251828632813251322130
private theorem box12112_29_gram537_checked : box12112_29_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram536_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram537_run (by decide +kernel)

private def box12112_29_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram536_right.bind (run row12112Orientation.signs 13 0x8196918686929271619892867283918286328132613292712130))).map Grid.toRows)
private def box12112_29_gram538_run0 : Option (Grid 12) := box12112_29_gram538_run0Rows.map Grid.ofRows
private theorem box12112_29_gram538_run0_eq : (box12112_29_gram536_right.bind (run row12112Orientation.signs 13 0x8196918686929271619892867283918286328132613292712130)) = box12112_29_gram538_run0 := by decide +kernel

private theorem box12112_29_gram538_run : box12112_29_gram536_right.bind (run row12112Orientation.signs 13 0x8196918686929271619892867283918286328132613292712130) = box12112_29_gram538_run0 :=
  box12112_29_gram538_run0_eq

def box12112_29_gram538 : Tree 12 := .close 13 0x8196918686929271619892867283918286328132613292712130
private theorem box12112_29_gram538_checked : box12112_29_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram538_run (by decide +kernel)

def box12112_29_gram536 : Tree 12 := .split 3 0x817371327283 2 3 (68768094180803) box12112_29_gram537 box12112_29_gram538
private theorem box12112_29_gram536_checked : box12112_29_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram536_run box12112_29_gram536_left_eq box12112_29_gram536_right_eq box12112_29_gram537_checked box12112_29_gram538_checked

private def box12112_29_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram535_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b376b165768372838632))).map Grid.toRows)
private def box12112_29_gram539_run0 : Option (Grid 12) := box12112_29_gram539_run0Rows.map Grid.ofRows
private theorem box12112_29_gram539_run0_eq : (box12112_29_gram535_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b376b165768372838632)) = box12112_29_gram539_run0 := by decide +kernel

private theorem box12112_29_gram539_run : box12112_29_gram535_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b376b165768372838632) = box12112_29_gram539_run0 :=
  box12112_29_gram539_run0_eq

private def box12112_29_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram539_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram539_left : Option (Grid 12) := box12112_29_gram539_leftRows.map Grid.ofRows
private theorem box12112_29_gram539_left_eq : splitChild? row12112Orientation.signs box12112_29_gram539_run0 0 0 2 3 (68768094180803) false = box12112_29_gram539_left := by decide +kernel

private def box12112_29_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram539_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram539_right : Option (Grid 12) := box12112_29_gram539_rightRows.map Grid.ofRows
private theorem box12112_29_gram539_right_eq : splitChild? row12112Orientation.signs box12112_29_gram539_run0 0 0 2 3 (68768094180803) true = box12112_29_gram539_right := by decide +kernel

private def box12112_29_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram539_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_29_gram540_run0 : Option (Grid 12) := box12112_29_gram540_run0Rows.map Grid.ofRows
private theorem box12112_29_gram540_run0_eq : (box12112_29_gram539_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_29_gram540_run0 := by decide +kernel

private theorem box12112_29_gram540_run : box12112_29_gram539_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_29_gram540_run0 :=
  box12112_29_gram540_run0_eq

def box12112_29_gram540 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_29_gram540_checked : box12112_29_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram540_run (by decide +kernel)

private def box12112_29_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram539_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_29_gram541_run0 : Option (Grid 12) := box12112_29_gram541_run0Rows.map Grid.ofRows
private theorem box12112_29_gram541_run0_eq : (box12112_29_gram539_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130)) = box12112_29_gram541_run0 := by decide +kernel

private theorem box12112_29_gram541_run : box12112_29_gram539_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130) = box12112_29_gram541_run0 :=
  box12112_29_gram541_run0_eq

def box12112_29_gram541 : Tree 12 := .close 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130
private theorem box12112_29_gram541_checked : box12112_29_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram541_run (by decide +kernel)

def box12112_29_gram539 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b376b165768372838632 2 3 (68768094180803) box12112_29_gram540 box12112_29_gram541
private theorem box12112_29_gram539_checked : box12112_29_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram535_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram539_run box12112_29_gram539_left_eq box12112_29_gram539_right_eq box12112_29_gram540_checked box12112_29_gram541_checked

def box12112_29_gram535 : Tree 12 := .split 6 0x867381737632713272837263 2 8 (-108078129635757) box12112_29_gram536 box12112_29_gram539
private theorem box12112_29_gram535_checked : box12112_29_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram535_run box12112_29_gram535_left_eq box12112_29_gram535_right_eq box12112_29_gram536_checked box12112_29_gram539_checked

private theorem box12112_29_gram542_run : box12112_29_gram534_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram534_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram534_right

private def box12112_29_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram534_right 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram542_left : Option (Grid 12) := box12112_29_gram542_leftRows.map Grid.ofRows
private theorem box12112_29_gram542_left_eq : splitChild? row12112Orientation.signs box12112_29_gram534_right 0 0 2 8 (-108078129635757) false = box12112_29_gram542_left := by decide +kernel

private def box12112_29_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram534_right 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram542_right : Option (Grid 12) := box12112_29_gram542_rightRows.map Grid.ofRows
private theorem box12112_29_gram542_right_eq : splitChild? row12112Orientation.signs box12112_29_gram534_right 0 0 2 8 (-108078129635757) true = box12112_29_gram542_right := by decide +kernel

private def box12112_29_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram542_left.bind (run row12112Orientation.signs 10 0x9183936286528152653251329271728353828132))).map Grid.toRows)
private def box12112_29_gram543_run0 : Option (Grid 12) := box12112_29_gram543_run0Rows.map Grid.ofRows
private theorem box12112_29_gram543_run0_eq : (box12112_29_gram542_left.bind (run row12112Orientation.signs 10 0x9183936286528152653251329271728353828132)) = box12112_29_gram543_run0 := by decide +kernel

private theorem box12112_29_gram543_run : box12112_29_gram542_left.bind (run row12112Orientation.signs 10 0x9183936286528152653251329271728353828132) = box12112_29_gram543_run0 :=
  box12112_29_gram543_run0_eq

private def box12112_29_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram543_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram543_left : Option (Grid 12) := box12112_29_gram543_leftRows.map Grid.ofRows
private theorem box12112_29_gram543_left_eq : splitChild? row12112Orientation.signs box12112_29_gram543_run0 0 0 2 3 (68768094180803) false = box12112_29_gram543_left := by decide +kernel

private def box12112_29_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram543_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram543_right : Option (Grid 12) := box12112_29_gram543_rightRows.map Grid.ofRows
private theorem box12112_29_gram543_right_eq : splitChild? row12112Orientation.signs box12112_29_gram543_run0 0 0 2 3 (68768094180803) true = box12112_29_gram543_right := by decide +kernel

private def box12112_29_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram543_left.bind (run row12112Orientation.signs 31 0x321021b7b1a5a194b563b263a9829182b3726532713251329271a2519286b276b165a1947683728391837183b26353825182936286328132513292712130))).map Grid.toRows)
private def box12112_29_gram544_run0 : Option (Grid 12) := box12112_29_gram544_run0Rows.map Grid.ofRows
private theorem box12112_29_gram544_run0_eq : (box12112_29_gram543_left.bind (run row12112Orientation.signs 31 0x321021b7b1a5a194b563b263a9829182b3726532713251329271a2519286b276b165a1947683728391837183b26353825182936286328132513292712130)) = box12112_29_gram544_run0 := by decide +kernel

private theorem box12112_29_gram544_run : box12112_29_gram543_left.bind (run row12112Orientation.signs 31 0x321021b7b1a5a194b563b263a9829182b3726532713251329271a2519286b276b165a1947683728391837183b26353825182936286328132513292712130) = box12112_29_gram544_run0 :=
  box12112_29_gram544_run0_eq

def box12112_29_gram544 : Tree 12 := .close 31 0x321021b7b1a5a194b563b263a9829182b3726532713251329271a2519286b276b165a1947683728391837183b26353825182936286328132513292712130
private theorem box12112_29_gram544_checked : box12112_29_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram543_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram544_run (by decide +kernel)

private def box12112_29_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram543_right.bind (run row12112Orientation.signs 28 0x8641869061988491907180318690819691839362906286328132927190719286867381737632713270327283726386326132603290212130))).map Grid.toRows)
private def box12112_29_gram545_run0 : Option (Grid 12) := box12112_29_gram545_run0Rows.map Grid.ofRows
private theorem box12112_29_gram545_run0_eq : (box12112_29_gram543_right.bind (run row12112Orientation.signs 28 0x8641869061988491907180318690819691839362906286328132927190719286867381737632713270327283726386326132603290212130)) = box12112_29_gram545_run0 := by decide +kernel

private theorem box12112_29_gram545_run : box12112_29_gram543_right.bind (run row12112Orientation.signs 28 0x8641869061988491907180318690819691839362906286328132927190719286867381737632713270327283726386326132603290212130) = box12112_29_gram545_run0 :=
  box12112_29_gram545_run0_eq

def box12112_29_gram545 : Tree 12 := .close 28 0x8641869061988491907180318690819691839362906286328132927190719286867381737632713270327283726386326132603290212130
private theorem box12112_29_gram545_checked : box12112_29_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram545_run (by decide +kernel)

def box12112_29_gram543 : Tree 12 := .split 10 0x9183936286528152653251329271728353828132 2 3 (68768094180803) box12112_29_gram544 box12112_29_gram545
private theorem box12112_29_gram543_checked : box12112_29_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram543_run box12112_29_gram543_left_eq box12112_29_gram543_right_eq box12112_29_gram544_checked box12112_29_gram545_checked

private def box12112_29_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram542_right.bind (run row12112Orientation.signs 9 0xb263b372b276b16576837632728386528152))).map Grid.toRows)
private def box12112_29_gram546_run0 : Option (Grid 12) := box12112_29_gram546_run0Rows.map Grid.ofRows
private theorem box12112_29_gram546_run0_eq : (box12112_29_gram542_right.bind (run row12112Orientation.signs 9 0xb263b372b276b16576837632728386528152)) = box12112_29_gram546_run0 := by decide +kernel

private theorem box12112_29_gram546_run : box12112_29_gram542_right.bind (run row12112Orientation.signs 9 0xb263b372b276b16576837632728386528152) = box12112_29_gram546_run0 :=
  box12112_29_gram546_run0_eq

private def box12112_29_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram546_run0 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram546_left : Option (Grid 12) := box12112_29_gram546_leftRows.map Grid.ofRows
private theorem box12112_29_gram546_left_eq : splitChild? row12112Orientation.signs box12112_29_gram546_run0 0 0 2 3 (68768094180803) false = box12112_29_gram546_left := by decide +kernel

private def box12112_29_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram546_run0 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram546_right : Option (Grid 12) := box12112_29_gram546_rightRows.map Grid.ofRows
private theorem box12112_29_gram546_right_eq : splitChild? row12112Orientation.signs box12112_29_gram546_run0 0 0 2 3 (68768094180803) true = box12112_29_gram546_right := by decide +kernel

private def box12112_29_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram546_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130))).map Grid.toRows)
private def box12112_29_gram547_run0 : Option (Grid 12) := box12112_29_gram547_run0Rows.map Grid.ofRows
private theorem box12112_29_gram547_run0_eq : (box12112_29_gram546_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130)) = box12112_29_gram547_run0 := by decide +kernel

private theorem box12112_29_gram547_run : box12112_29_gram546_left.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130) = box12112_29_gram547_run0 :=
  box12112_29_gram547_run0_eq

def box12112_29_gram547 : Tree 12 := .close 10 0x6194918464834381846191828632813261322130
private theorem box12112_29_gram547_checked : box12112_29_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram546_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram547_run (by decide +kernel)

private def box12112_29_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram546_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_29_gram548_run0 : Option (Grid 12) := box12112_29_gram548_run0Rows.map Grid.ofRows
private theorem box12112_29_gram548_run0_eq : (box12112_29_gram546_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_29_gram548_run0 := by decide +kernel

private theorem box12112_29_gram548_run : box12112_29_gram546_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_29_gram548_run0 :=
  box12112_29_gram548_run0_eq

def box12112_29_gram548 : Tree 12 := .close 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_29_gram548_checked : box12112_29_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram546_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram548_run (by decide +kernel)

def box12112_29_gram546 : Tree 12 := .split 9 0xb263b372b276b16576837632728386528152 2 3 (68768094180803) box12112_29_gram547 box12112_29_gram548
private theorem box12112_29_gram546_checked : box12112_29_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram546_run box12112_29_gram546_left_eq box12112_29_gram546_right_eq box12112_29_gram547_checked box12112_29_gram548_checked

def box12112_29_gram542 : Tree 12 := .split 0 0x0 2 8 (-108078129635757) box12112_29_gram543 box12112_29_gram546
private theorem box12112_29_gram542_checked : box12112_29_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram534_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram542_run box12112_29_gram542_left_eq box12112_29_gram542_right_eq box12112_29_gram543_checked box12112_29_gram546_checked

def box12112_29_gram534 : Tree 12 := .split 5 0x51325162653261322130 3 6 (-13858654528021) box12112_29_gram535 box12112_29_gram542
private theorem box12112_29_gram534_checked : box12112_29_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram533_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram534_run box12112_29_gram534_left_eq box12112_29_gram534_right_eq box12112_29_gram535_checked box12112_29_gram542_checked

private def box12112_29_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram533_right.bind (run row12112Orientation.signs 7 0x9271512072835063813260322130))).map Grid.toRows)
private def box12112_29_gram549_run0 : Option (Grid 12) := box12112_29_gram549_run0Rows.map Grid.ofRows
private theorem box12112_29_gram549_run0_eq : (box12112_29_gram533_right.bind (run row12112Orientation.signs 7 0x9271512072835063813260322130)) = box12112_29_gram549_run0 := by decide +kernel

private theorem box12112_29_gram549_run : box12112_29_gram533_right.bind (run row12112Orientation.signs 7 0x9271512072835063813260322130) = box12112_29_gram549_run0 :=
  box12112_29_gram549_run0_eq

private def box12112_29_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram549_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram549_left : Option (Grid 12) := box12112_29_gram549_leftRows.map Grid.ofRows
private theorem box12112_29_gram549_left_eq : splitChild? row12112Orientation.signs box12112_29_gram549_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram549_left := by decide +kernel

private def box12112_29_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram549_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram549_right : Option (Grid 12) := box12112_29_gram549_rightRows.map Grid.ofRows
private theorem box12112_29_gram549_right_eq : splitChild? row12112Orientation.signs box12112_29_gram549_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram549_right := by decide +kernel

private def box12112_29_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram549_left.bind (run row12112Orientation.signs 5 0x92719183867393628632))).map Grid.toRows)
private def box12112_29_gram550_run0 : Option (Grid 12) := box12112_29_gram550_run0Rows.map Grid.ofRows
private theorem box12112_29_gram550_run0_eq : (box12112_29_gram549_left.bind (run row12112Orientation.signs 5 0x92719183867393628632)) = box12112_29_gram550_run0 := by decide +kernel

private theorem box12112_29_gram550_run : box12112_29_gram549_left.bind (run row12112Orientation.signs 5 0x92719183867393628632) = box12112_29_gram550_run0 :=
  box12112_29_gram550_run0_eq

private def box12112_29_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram550_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram550_left : Option (Grid 12) := box12112_29_gram550_leftRows.map Grid.ofRows
private theorem box12112_29_gram550_left_eq : splitChild? row12112Orientation.signs box12112_29_gram550_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram550_left := by decide +kernel

private def box12112_29_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram550_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram550_right : Option (Grid 12) := box12112_29_gram550_rightRows.map Grid.ofRows
private theorem box12112_29_gram550_right_eq : splitChild? row12112Orientation.signs box12112_29_gram550_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram550_right := by decide +kernel

private def box12112_29_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram550_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132))).map Grid.toRows)
private def box12112_29_gram551_run0 : Option (Grid 12) := box12112_29_gram551_run0Rows.map Grid.ofRows
private theorem box12112_29_gram551_run0_eq : (box12112_29_gram550_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132)) = box12112_29_gram551_run0 := by decide +kernel

private theorem box12112_29_gram551_run : box12112_29_gram550_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132) = box12112_29_gram551_run0 :=
  box12112_29_gram551_run0_eq

def box12112_29_gram551 : Tree 12 := .close 9 0x986286329271829692867283918386328132
private theorem box12112_29_gram551_checked : box12112_29_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram550_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram551_run (by decide +kernel)

private def box12112_29_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram550_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_29_gram552_run0 : Option (Grid 12) := box12112_29_gram552_run0Rows.map Grid.ofRows
private theorem box12112_29_gram552_run0_eq : (box12112_29_gram550_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_29_gram552_run0 := by decide +kernel

private theorem box12112_29_gram552_run : box12112_29_gram550_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_29_gram552_run0 :=
  box12112_29_gram552_run0_eq

private def box12112_29_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram552_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram552_left : Option (Grid 12) := box12112_29_gram552_leftRows.map Grid.ofRows
private theorem box12112_29_gram552_left_eq : splitChild? row12112Orientation.signs box12112_29_gram552_run0 0 0 2 3 (84544481987589) false = box12112_29_gram552_left := by decide +kernel

private def box12112_29_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram552_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram552_right : Option (Grid 12) := box12112_29_gram552_rightRows.map Grid.ofRows
private theorem box12112_29_gram552_right_eq : splitChild? row12112Orientation.signs box12112_29_gram552_run0 0 0 2 3 (84544481987589) true = box12112_29_gram552_right := by decide +kernel

private def box12112_29_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram552_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362927192869183867381739362763271327283813261322130))).map Grid.toRows)
private def box12112_29_gram553_run0 : Option (Grid 12) := box12112_29_gram553_run0Rows.map Grid.ofRows
private theorem box12112_29_gram553_run0_eq : (box12112_29_gram552_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362927192869183867381739362763271327283813261322130)) = box12112_29_gram553_run0 := by decide +kernel

private theorem box12112_29_gram553_run : box12112_29_gram552_left.bind (run row12112Orientation.signs 19 0x2198829681969286918386929362927192869183867381739362763271327283813261322130) = box12112_29_gram553_run0 :=
  box12112_29_gram553_run0_eq

def box12112_29_gram553 : Tree 12 := .close 19 0x2198829681969286918386929362927192869183867381739362763271327283813261322130
private theorem box12112_29_gram553_checked : box12112_29_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram553_run (by decide +kernel)

private def box12112_29_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram552_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_29_gram554_run0 : Option (Grid 12) := box12112_29_gram554_run0Rows.map Grid.ofRows
private theorem box12112_29_gram554_run0_eq : (box12112_29_gram552_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_29_gram554_run0 := by decide +kernel

private theorem box12112_29_gram554_run : box12112_29_gram552_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_29_gram554_run0 :=
  box12112_29_gram554_run0_eq

def box12112_29_gram554 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_29_gram554_checked : box12112_29_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram554_run (by decide +kernel)

def box12112_29_gram552 : Tree 12 := .split 1 0x9286 2 3 (84544481987589) box12112_29_gram553 box12112_29_gram554
private theorem box12112_29_gram552_checked : box12112_29_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram552_run box12112_29_gram552_left_eq box12112_29_gram552_right_eq box12112_29_gram553_checked box12112_29_gram554_checked

def box12112_29_gram550 : Tree 12 := .split 5 0x92719183867393628632 2 8 (-108078129635757) box12112_29_gram551 box12112_29_gram552
private theorem box12112_29_gram550_checked : box12112_29_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram550_run box12112_29_gram550_left_eq box12112_29_gram550_right_eq box12112_29_gram551_checked box12112_29_gram552_checked

private def box12112_29_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram549_right.bind (run row12112Orientation.signs 3 0x768386739362))).map Grid.toRows)
private def box12112_29_gram555_run0 : Option (Grid 12) := box12112_29_gram555_run0Rows.map Grid.ofRows
private theorem box12112_29_gram555_run0_eq : (box12112_29_gram549_right.bind (run row12112Orientation.signs 3 0x768386739362)) = box12112_29_gram555_run0 := by decide +kernel

private theorem box12112_29_gram555_run : box12112_29_gram549_right.bind (run row12112Orientation.signs 3 0x768386739362) = box12112_29_gram555_run0 :=
  box12112_29_gram555_run0_eq

private def box12112_29_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram555_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram555_left : Option (Grid 12) := box12112_29_gram555_leftRows.map Grid.ofRows
private theorem box12112_29_gram555_left_eq : splitChild? row12112Orientation.signs box12112_29_gram555_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram555_left := by decide +kernel

private def box12112_29_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram555_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram555_right : Option (Grid 12) := box12112_29_gram555_rightRows.map Grid.ofRows
private theorem box12112_29_gram555_right_eq : splitChild? row12112Orientation.signs box12112_29_gram555_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram555_right := by decide +kernel

private def box12112_29_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram555_left.bind (run row12112Orientation.signs 14 0x98628632927182969286918386929362927192867283918386328132))).map Grid.toRows)
private def box12112_29_gram556_run0 : Option (Grid 12) := box12112_29_gram556_run0Rows.map Grid.ofRows
private theorem box12112_29_gram556_run0_eq : (box12112_29_gram555_left.bind (run row12112Orientation.signs 14 0x98628632927182969286918386929362927192867283918386328132)) = box12112_29_gram556_run0 := by decide +kernel

private theorem box12112_29_gram556_run : box12112_29_gram555_left.bind (run row12112Orientation.signs 14 0x98628632927182969286918386929362927192867283918386328132) = box12112_29_gram556_run0 :=
  box12112_29_gram556_run0_eq

def box12112_29_gram556 : Tree 12 := .close 14 0x98628632927182969286918386929362927192867283918386328132
private theorem box12112_29_gram556_checked : box12112_29_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram556_run (by decide +kernel)

private theorem box12112_29_gram557_run : box12112_29_gram555_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram555_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram555_right

private def box12112_29_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram555_right 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram557_left : Option (Grid 12) := box12112_29_gram557_leftRows.map Grid.ofRows
private theorem box12112_29_gram557_left_eq : splitChild? row12112Orientation.signs box12112_29_gram555_right 0 0 2 3 (84544481987589) false = box12112_29_gram557_left := by decide +kernel

private def box12112_29_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram555_right 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram557_right : Option (Grid 12) := box12112_29_gram557_rightRows.map Grid.ofRows
private theorem box12112_29_gram557_right_eq : splitChild? row12112Orientation.signs box12112_29_gram555_right 0 0 2 3 (84544481987589) true = box12112_29_gram557_right := by decide +kernel

private def box12112_29_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram557_left.bind (run row12112Orientation.signs 32 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086a194b263918251829082b3729062863281328032927190719286b276867381738052763265327132513270325032728391835382b16290628632613260322130))).map Grid.toRows)
private def box12112_29_gram558_run0 : Option (Grid 12) := box12112_29_gram558_run0Rows.map Grid.ofRows
private theorem box12112_29_gram558_run0_eq : (box12112_29_gram557_left.bind (run row12112Orientation.signs 32 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086a194b263918251829082b3729062863281328032927190719286b276867381738052763265327132513270325032728391835382b16290628632613260322130)) = box12112_29_gram558_run0 := by decide +kernel

private def box12112_29_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram558_run0.bind (run row12112Orientation.signs 15 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086))).map Grid.toRows)
private def box12112_29_gram558_run32 : Option (Grid 12) := box12112_29_gram558_run32Rows.map Grid.ofRows
private theorem box12112_29_gram558_run32_eq : (box12112_29_gram558_run0.bind (run row12112Orientation.signs 15 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086)) = box12112_29_gram558_run32 := by decide +kernel

private theorem box12112_29_gram558_run : box12112_29_gram557_left.bind (run row12112Orientation.signs 47 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086a194b263918251829082b3729062863281328032927190719286b276867381738052763265327132513270325032728391835382b16290628632613260322130) = box12112_29_gram558_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086a194b263918251829082b3729062863281328032927190719286b276867381738052763265327132513270325032728391835382b16290628632613260322130 box12112_29_gram558_run0_eq (box12112_29_gram558_run32_eq)

def box12112_29_gram558 : Tree 12 := .close 47 0x619861b781969186b1a5a1947683b563a9826582b372b172a25186909086a194b263918251829082b3729062863281328032927190719286b276867381738052763265327132513270325032728391835382b16290628632613260322130
private theorem box12112_29_gram558_checked : box12112_29_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram558_run (by decide +kernel)

private def box12112_29_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram557_right.bind (run row12112Orientation.signs 30 0x986286329271869082969286906591837183816386929582936290629271907190219286728391837063936286326532813261326032503292712130))).map Grid.toRows)
private def box12112_29_gram559_run0 : Option (Grid 12) := box12112_29_gram559_run0Rows.map Grid.ofRows
private theorem box12112_29_gram559_run0_eq : (box12112_29_gram557_right.bind (run row12112Orientation.signs 30 0x986286329271869082969286906591837183816386929582936290629271907190219286728391837063936286326532813261326032503292712130)) = box12112_29_gram559_run0 := by decide +kernel

private theorem box12112_29_gram559_run : box12112_29_gram557_right.bind (run row12112Orientation.signs 30 0x986286329271869082969286906591837183816386929582936290629271907190219286728391837063936286326532813261326032503292712130) = box12112_29_gram559_run0 :=
  box12112_29_gram559_run0_eq

def box12112_29_gram559 : Tree 12 := .close 30 0x986286329271869082969286906591837183816386929582936290629271907190219286728391837063936286326532813261326032503292712130
private theorem box12112_29_gram559_checked : box12112_29_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram559_run (by decide +kernel)

def box12112_29_gram557 : Tree 12 := .split 0 0x0 2 3 (84544481987589) box12112_29_gram558 box12112_29_gram559
private theorem box12112_29_gram557_checked : box12112_29_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram557_run box12112_29_gram557_left_eq box12112_29_gram557_right_eq box12112_29_gram558_checked box12112_29_gram559_checked

def box12112_29_gram555 : Tree 12 := .split 3 0x768386739362 2 8 (-108078129635757) box12112_29_gram556 box12112_29_gram557
private theorem box12112_29_gram555_checked : box12112_29_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram549_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram555_run box12112_29_gram555_left_eq box12112_29_gram555_right_eq box12112_29_gram556_checked box12112_29_gram557_checked

def box12112_29_gram549 : Tree 12 := .split 7 0x9271512072835063813260322130 3 6 (-13858654528021) box12112_29_gram550 box12112_29_gram555
private theorem box12112_29_gram549_checked : box12112_29_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram549_run box12112_29_gram549_left_eq box12112_29_gram549_right_eq box12112_29_gram550_checked box12112_29_gram555_checked

def box12112_29_gram533 : Tree 12 := .split 0 0x0 2 3 (76656288084196) box12112_29_gram534 box12112_29_gram549
private theorem box12112_29_gram533_checked : box12112_29_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram532_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram533_run box12112_29_gram533_left_eq box12112_29_gram533_right_eq box12112_29_gram534_checked box12112_29_gram549_checked

private def box12112_29_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram532_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram560_run0 : Option (Grid 12) := box12112_29_gram560_run0Rows.map Grid.ofRows
private theorem box12112_29_gram560_run0_eq : (box12112_29_gram532_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram560_run0 := by decide +kernel

private theorem box12112_29_gram560_run : box12112_29_gram532_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram560_run0 :=
  box12112_29_gram560_run0_eq

private def box12112_29_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram560_run0 0 0 2 3 (76656288084196) false).map Grid.toRows)
private def box12112_29_gram560_left : Option (Grid 12) := box12112_29_gram560_leftRows.map Grid.ofRows
private theorem box12112_29_gram560_left_eq : splitChild? row12112Orientation.signs box12112_29_gram560_run0 0 0 2 3 (76656288084196) false = box12112_29_gram560_left := by decide +kernel

private def box12112_29_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram560_run0 0 0 2 3 (76656288084196) true).map Grid.toRows)
private def box12112_29_gram560_right : Option (Grid 12) := box12112_29_gram560_rightRows.map Grid.ofRows
private theorem box12112_29_gram560_right_eq : splitChild? row12112Orientation.signs box12112_29_gram560_run0 0 0 2 3 (76656288084196) true = box12112_29_gram560_right := by decide +kernel

private def box12112_29_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram560_left.bind (run row12112Orientation.signs 10 0xb276768386324210728351628652653261322130))).map Grid.toRows)
private def box12112_29_gram561_run0 : Option (Grid 12) := box12112_29_gram561_run0Rows.map Grid.ofRows
private theorem box12112_29_gram561_run0_eq : (box12112_29_gram560_left.bind (run row12112Orientation.signs 10 0xb276768386324210728351628652653261322130)) = box12112_29_gram561_run0 := by decide +kernel

private theorem box12112_29_gram561_run : box12112_29_gram560_left.bind (run row12112Orientation.signs 10 0xb276768386324210728351628652653261322130) = box12112_29_gram561_run0 :=
  box12112_29_gram561_run0_eq

private def box12112_29_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram561_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram561_left : Option (Grid 12) := box12112_29_gram561_leftRows.map Grid.ofRows
private theorem box12112_29_gram561_left_eq : splitChild? row12112Orientation.signs box12112_29_gram561_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram561_left := by decide +kernel

private def box12112_29_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram561_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram561_right : Option (Grid 12) := box12112_29_gram561_rightRows.map Grid.ofRows
private theorem box12112_29_gram561_right_eq : splitChild? row12112Orientation.signs box12112_29_gram561_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram561_right := by decide +kernel

private theorem box12112_29_gram562_run : box12112_29_gram561_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram561_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram561_left

private def box12112_29_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram561_left 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram562_left : Option (Grid 12) := box12112_29_gram562_leftRows.map Grid.ofRows
private theorem box12112_29_gram562_left_eq : splitChild? row12112Orientation.signs box12112_29_gram561_left 0 0 2 8 (-85577842500924) false = box12112_29_gram562_left := by decide +kernel

private def box12112_29_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram561_left 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram562_right : Option (Grid 12) := box12112_29_gram562_rightRows.map Grid.ofRows
private theorem box12112_29_gram562_right_eq : splitChild? row12112Orientation.signs box12112_29_gram561_left 0 0 2 8 (-85577842500924) true = box12112_29_gram562_right := by decide +kernel

private theorem box12112_29_gram563_run : box12112_29_gram562_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram562_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram562_left

private def box12112_29_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram562_left 0 0 2 3 (68768094180803) false).map Grid.toRows)
private def box12112_29_gram563_left : Option (Grid 12) := box12112_29_gram563_leftRows.map Grid.ofRows
private theorem box12112_29_gram563_left_eq : splitChild? row12112Orientation.signs box12112_29_gram562_left 0 0 2 3 (68768094180803) false = box12112_29_gram563_left := by decide +kernel

private def box12112_29_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram562_left 0 0 2 3 (68768094180803) true).map Grid.toRows)
private def box12112_29_gram563_right : Option (Grid 12) := box12112_29_gram563_rightRows.map Grid.ofRows
private theorem box12112_29_gram563_right_eq : splitChild? row12112Orientation.signs box12112_29_gram562_left 0 0 2 3 (68768094180803) true = box12112_29_gram563_right := by decide +kernel

private def box12112_29_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram563_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130))).map Grid.toRows)
private def box12112_29_gram564_run0 : Option (Grid 12) := box12112_29_gram564_run0Rows.map Grid.ofRows
private theorem box12112_29_gram564_run0_eq : (box12112_29_gram563_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130)) = box12112_29_gram564_run0 := by decide +kernel

private theorem box12112_29_gram564_run : box12112_29_gram563_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130) = box12112_29_gram564_run0 :=
  box12112_29_gram564_run0_eq

def box12112_29_gram564 : Tree 12 := .close 10 0x6194918464839182438184618632813261322130
private theorem box12112_29_gram564_checked : box12112_29_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram563_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram564_run (by decide +kernel)

private def box12112_29_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram563_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130))).map Grid.toRows)
private def box12112_29_gram565_run0 : Option (Grid 12) := box12112_29_gram565_run0Rows.map Grid.ofRows
private theorem box12112_29_gram565_run0_eq : (box12112_29_gram563_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130)) = box12112_29_gram565_run0 := by decide +kernel

private theorem box12112_29_gram565_run : box12112_29_gram563_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130) = box12112_29_gram565_run0 :=
  box12112_29_gram565_run0_eq

def box12112_29_gram565 : Tree 12 := .close 11 0x61949184648384539182438184615382813261322130
private theorem box12112_29_gram565_checked : box12112_29_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram563_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram565_run (by decide +kernel)

def box12112_29_gram563 : Tree 12 := .split 0 0x0 2 3 (68768094180803) box12112_29_gram564 box12112_29_gram565
private theorem box12112_29_gram563_checked : box12112_29_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram563_run box12112_29_gram563_left_eq box12112_29_gram563_right_eq box12112_29_gram564_checked box12112_29_gram565_checked

private def box12112_29_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram562_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_29_gram566_run0 : Option (Grid 12) := box12112_29_gram566_run0Rows.map Grid.ofRows
private theorem box12112_29_gram566_run0_eq : (box12112_29_gram562_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_29_gram566_run0 := by decide +kernel

private theorem box12112_29_gram566_run : box12112_29_gram562_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_29_gram566_run0 :=
  box12112_29_gram566_run0_eq

def box12112_29_gram566 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_29_gram566_checked : box12112_29_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram566_run (by decide +kernel)

def box12112_29_gram562 : Tree 12 := .split 0 0x0 2 8 (-85577842500924) box12112_29_gram563 box12112_29_gram566
private theorem box12112_29_gram562_checked : box12112_29_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram562_run box12112_29_gram562_left_eq box12112_29_gram562_right_eq box12112_29_gram563_checked box12112_29_gram566_checked

private def box12112_29_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram561_right.bind (run row12112Orientation.signs 32 0xb387b8738673b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372863261326032))).map Grid.toRows)
private def box12112_29_gram567_run0 : Option (Grid 12) := box12112_29_gram567_run0Rows.map Grid.ofRows
private theorem box12112_29_gram567_run0_eq : (box12112_29_gram561_right.bind (run row12112Orientation.signs 32 0xb387b8738673b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372863261326032)) = box12112_29_gram567_run0 := by decide +kernel

private def box12112_29_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram567_run0.bind (run row12112Orientation.signs 12 0xb387b8738673b263b832b38776b3b873b263b832b387b873))).map Grid.toRows)
private def box12112_29_gram567_run32 : Option (Grid 12) := box12112_29_gram567_run32Rows.map Grid.ofRows
private theorem box12112_29_gram567_run32_eq : (box12112_29_gram567_run0.bind (run row12112Orientation.signs 12 0xb387b8738673b263b832b38776b3b873b263b832b387b873)) = box12112_29_gram567_run32 := by decide +kernel

private theorem box12112_29_gram567_run : box12112_29_gram561_right.bind (run row12112Orientation.signs 44 0xb387b8738673b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372863261326032) = box12112_29_gram567_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b8738673b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372863261326032 box12112_29_gram567_run0_eq (box12112_29_gram567_run32_eq)

private def box12112_29_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram567_run32 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram567_left : Option (Grid 12) := box12112_29_gram567_leftRows.map Grid.ofRows
private theorem box12112_29_gram567_left_eq : splitChild? row12112Orientation.signs box12112_29_gram567_run32 0 0 2 8 (-85577842500924) false = box12112_29_gram567_left := by decide +kernel

private def box12112_29_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram567_run32 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram567_right : Option (Grid 12) := box12112_29_gram567_rightRows.map Grid.ofRows
private theorem box12112_29_gram567_right_eq : splitChild? row12112Orientation.signs box12112_29_gram567_run32 0 0 2 8 (-85577842500924) true = box12112_29_gram567_right := by decide +kernel

private def box12112_29_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram567_left.bind (run row12112Orientation.signs 20 0x8641843143214310421040814031806343b24251b38754969586b873b26365825182b83281325132))).map Grid.toRows)
private def box12112_29_gram568_run0 : Option (Grid 12) := box12112_29_gram568_run0Rows.map Grid.ofRows
private theorem box12112_29_gram568_run0_eq : (box12112_29_gram567_left.bind (run row12112Orientation.signs 20 0x8641843143214310421040814031806343b24251b38754969586b873b26365825182b83281325132)) = box12112_29_gram568_run0 := by decide +kernel

private theorem box12112_29_gram568_run : box12112_29_gram567_left.bind (run row12112Orientation.signs 20 0x8641843143214310421040814031806343b24251b38754969586b873b26365825182b83281325132) = box12112_29_gram568_run0 :=
  box12112_29_gram568_run0_eq

def box12112_29_gram568 : Tree 12 := .close 20 0x8641843143214310421040814031806343b24251b38754969586b873b26365825182b83281325132
private theorem box12112_29_gram568_checked : box12112_29_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram568_run (by decide +kernel)

private def box12112_29_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram567_right.bind (run row12112Orientation.signs 12 0x619491848421648042858465806365829182618286328132))).map Grid.toRows)
private def box12112_29_gram569_run0 : Option (Grid 12) := box12112_29_gram569_run0Rows.map Grid.ofRows
private theorem box12112_29_gram569_run0_eq : (box12112_29_gram567_right.bind (run row12112Orientation.signs 12 0x619491848421648042858465806365829182618286328132)) = box12112_29_gram569_run0 := by decide +kernel

private theorem box12112_29_gram569_run : box12112_29_gram567_right.bind (run row12112Orientation.signs 12 0x619491848421648042858465806365829182618286328132) = box12112_29_gram569_run0 :=
  box12112_29_gram569_run0_eq

def box12112_29_gram569 : Tree 12 := .close 12 0x619491848421648042858465806365829182618286328132
private theorem box12112_29_gram569_checked : box12112_29_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram569_run (by decide +kernel)

def box12112_29_gram567 : Tree 12 := .split 44 0xb387b8738673b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372863261326032 2 8 (-85577842500924) box12112_29_gram568 box12112_29_gram569
private theorem box12112_29_gram567_checked : box12112_29_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram567_run box12112_29_gram567_left_eq box12112_29_gram567_right_eq box12112_29_gram568_checked box12112_29_gram569_checked

def box12112_29_gram561 : Tree 12 := .split 10 0xb276768386324210728351628652653261322130 3 6 (-13858654528021) box12112_29_gram562 box12112_29_gram567
private theorem box12112_29_gram561_checked : box12112_29_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram561_run box12112_29_gram561_left_eq box12112_29_gram561_right_eq box12112_29_gram562_checked box12112_29_gram567_checked

private def box12112_29_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram560_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130))).map Grid.toRows)
private def box12112_29_gram570_run0 : Option (Grid 12) := box12112_29_gram570_run0Rows.map Grid.ofRows
private theorem box12112_29_gram570_run0_eq : (box12112_29_gram560_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130)) = box12112_29_gram570_run0 := by decide +kernel

private theorem box12112_29_gram570_run : box12112_29_gram560_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130) = box12112_29_gram570_run0 :=
  box12112_29_gram570_run0_eq

private def box12112_29_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram570_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram570_left : Option (Grid 12) := box12112_29_gram570_leftRows.map Grid.ofRows
private theorem box12112_29_gram570_left_eq : splitChild? row12112Orientation.signs box12112_29_gram570_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram570_left := by decide +kernel

private def box12112_29_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram570_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram570_right : Option (Grid 12) := box12112_29_gram570_rightRows.map Grid.ofRows
private theorem box12112_29_gram570_right_eq : splitChild? row12112Orientation.signs box12112_29_gram570_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram570_right := by decide +kernel

private def box12112_29_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram570_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_29_gram571_run0 : Option (Grid 12) := box12112_29_gram571_run0Rows.map Grid.ofRows
private theorem box12112_29_gram571_run0_eq : (box12112_29_gram570_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_29_gram571_run0 := by decide +kernel

private theorem box12112_29_gram571_run : box12112_29_gram570_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_29_gram571_run0 :=
  box12112_29_gram571_run0_eq

private def box12112_29_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram571_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram571_left : Option (Grid 12) := box12112_29_gram571_leftRows.map Grid.ofRows
private theorem box12112_29_gram571_left_eq : splitChild? row12112Orientation.signs box12112_29_gram571_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram571_left := by decide +kernel

private def box12112_29_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram571_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram571_right : Option (Grid 12) := box12112_29_gram571_rightRows.map Grid.ofRows
private theorem box12112_29_gram571_right_eq : splitChild? row12112Orientation.signs box12112_29_gram571_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram571_right := by decide +kernel

private def box12112_29_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram571_left.bind (run row12112Orientation.signs 5 0x91829271728353828132))).map Grid.toRows)
private def box12112_29_gram572_run0 : Option (Grid 12) := box12112_29_gram572_run0Rows.map Grid.ofRows
private theorem box12112_29_gram572_run0_eq : (box12112_29_gram571_left.bind (run row12112Orientation.signs 5 0x91829271728353828132)) = box12112_29_gram572_run0 := by decide +kernel

private theorem box12112_29_gram572_run : box12112_29_gram571_left.bind (run row12112Orientation.signs 5 0x91829271728353828132) = box12112_29_gram572_run0 :=
  box12112_29_gram572_run0_eq

private def box12112_29_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram572_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram572_left : Option (Grid 12) := box12112_29_gram572_leftRows.map Grid.ofRows
private theorem box12112_29_gram572_left_eq : splitChild? row12112Orientation.signs box12112_29_gram572_run0 0 0 2 3 (84544481987589) false = box12112_29_gram572_left := by decide +kernel

private def box12112_29_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram572_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram572_right : Option (Grid 12) := box12112_29_gram572_rightRows.map Grid.ofRows
private theorem box12112_29_gram572_right_eq : splitChild? row12112Orientation.signs box12112_29_gram572_run0 0 0 2 3 (84544481987589) true = box12112_29_gram572_right := by decide +kernel

private def box12112_29_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram572_left.bind (run row12112Orientation.signs 19 0x8491846186909182908290529271907192869062863281327132613280327032603250322130))).map Grid.toRows)
private def box12112_29_gram573_run0 : Option (Grid 12) := box12112_29_gram573_run0Rows.map Grid.ofRows
private theorem box12112_29_gram573_run0_eq : (box12112_29_gram572_left.bind (run row12112Orientation.signs 19 0x8491846186909182908290529271907192869062863281327132613280327032603250322130)) = box12112_29_gram573_run0 := by decide +kernel

private theorem box12112_29_gram573_run : box12112_29_gram572_left.bind (run row12112Orientation.signs 19 0x8491846186909182908290529271907192869062863281327132613280327032603250322130) = box12112_29_gram573_run0 :=
  box12112_29_gram573_run0_eq

def box12112_29_gram573 : Tree 12 := .close 19 0x8491846186909182908290529271907192869062863281327132613280327032603250322130
private theorem box12112_29_gram573_checked : box12112_29_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram573_run (by decide +kernel)

private def box12112_29_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram572_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130))).map Grid.toRows)
private def box12112_29_gram574_run0 : Option (Grid 12) := box12112_29_gram574_run0Rows.map Grid.ofRows
private theorem box12112_29_gram574_run0_eq : (box12112_29_gram572_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130)) = box12112_29_gram574_run0 := by decide +kernel

private theorem box12112_29_gram574_run : box12112_29_gram572_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130) = box12112_29_gram574_run0 :=
  box12112_29_gram574_run0_eq

def box12112_29_gram574 : Tree 12 := .close 17 0x43626432428142518431432143104210549651829562653281325132927140212130
private theorem box12112_29_gram574_checked : box12112_29_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram574_run (by decide +kernel)

def box12112_29_gram572 : Tree 12 := .split 5 0x91829271728353828132 2 3 (84544481987589) box12112_29_gram573 box12112_29_gram574
private theorem box12112_29_gram572_checked : box12112_29_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram572_run box12112_29_gram572_left_eq box12112_29_gram572_right_eq box12112_29_gram573_checked box12112_29_gram574_checked

private def box12112_29_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram571_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_29_gram575_run0 : Option (Grid 12) := box12112_29_gram575_run0Rows.map Grid.ofRows
private theorem box12112_29_gram575_run0_eq : (box12112_29_gram571_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_29_gram575_run0 := by decide +kernel

private theorem box12112_29_gram575_run : box12112_29_gram571_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_29_gram575_run0 :=
  box12112_29_gram575_run0_eq

private def box12112_29_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram575_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram575_left : Option (Grid 12) := box12112_29_gram575_leftRows.map Grid.ofRows
private theorem box12112_29_gram575_left_eq : splitChild? row12112Orientation.signs box12112_29_gram575_run0 0 0 2 3 (84544481987589) false = box12112_29_gram575_left := by decide +kernel

private def box12112_29_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram575_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram575_right : Option (Grid 12) := box12112_29_gram575_rightRows.map Grid.ofRows
private theorem box12112_29_gram575_right_eq : splitChild? row12112Orientation.signs box12112_29_gram575_run0 0 0 2 3 (84544481987589) true = box12112_29_gram575_right := by decide +kernel

private def box12112_29_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram575_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_29_gram576_run0 : Option (Grid 12) := box12112_29_gram576_run0Rows.map Grid.ofRows
private theorem box12112_29_gram576_run0_eq : (box12112_29_gram575_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_29_gram576_run0 := by decide +kernel

private theorem box12112_29_gram576_run : box12112_29_gram575_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_29_gram576_run0 :=
  box12112_29_gram576_run0_eq

def box12112_29_gram576 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_29_gram576_checked : box12112_29_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram576_run (by decide +kernel)

private def box12112_29_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram575_right.bind (run row12112Orientation.signs 4 0x8194918284212130))).map Grid.toRows)
private def box12112_29_gram577_run0 : Option (Grid 12) := box12112_29_gram577_run0Rows.map Grid.ofRows
private theorem box12112_29_gram577_run0_eq : (box12112_29_gram575_right.bind (run row12112Orientation.signs 4 0x8194918284212130)) = box12112_29_gram577_run0 := by decide +kernel

private theorem box12112_29_gram577_run : box12112_29_gram575_right.bind (run row12112Orientation.signs 4 0x8194918284212130) = box12112_29_gram577_run0 :=
  box12112_29_gram577_run0_eq

def box12112_29_gram577 : Tree 12 := .close 4 0x8194918284212130
private theorem box12112_29_gram577_checked : box12112_29_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram577_run (by decide +kernel)

def box12112_29_gram575 : Tree 12 := .split 2 0x42858132 2 3 (84544481987589) box12112_29_gram576 box12112_29_gram577
private theorem box12112_29_gram575_checked : box12112_29_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram575_run box12112_29_gram575_left_eq box12112_29_gram575_right_eq box12112_29_gram576_checked box12112_29_gram577_checked

def box12112_29_gram571 : Tree 12 := .split 1 0x8673 2 8 (-85577842500924) box12112_29_gram572 box12112_29_gram575
private theorem box12112_29_gram571_checked : box12112_29_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram571_run box12112_29_gram571_left_eq box12112_29_gram571_right_eq box12112_29_gram572_checked box12112_29_gram575_checked

private def box12112_29_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram570_right.bind (run row12112Orientation.signs 2 0x86737632))).map Grid.toRows)
private def box12112_29_gram578_run0 : Option (Grid 12) := box12112_29_gram578_run0Rows.map Grid.ofRows
private theorem box12112_29_gram578_run0_eq : (box12112_29_gram570_right.bind (run row12112Orientation.signs 2 0x86737632)) = box12112_29_gram578_run0 := by decide +kernel

private theorem box12112_29_gram578_run : box12112_29_gram570_right.bind (run row12112Orientation.signs 2 0x86737632) = box12112_29_gram578_run0 :=
  box12112_29_gram578_run0_eq

private def box12112_29_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram578_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram578_left : Option (Grid 12) := box12112_29_gram578_leftRows.map Grid.ofRows
private theorem box12112_29_gram578_left_eq : splitChild? row12112Orientation.signs box12112_29_gram578_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram578_left := by decide +kernel

private def box12112_29_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram578_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram578_right : Option (Grid 12) := box12112_29_gram578_rightRows.map Grid.ofRows
private theorem box12112_29_gram578_right_eq : splitChild? row12112Orientation.signs box12112_29_gram578_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram578_right := by decide +kernel

private def box12112_29_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram578_left.bind (run row12112Orientation.signs 7 0x9182928672837183658286328132))).map Grid.toRows)
private def box12112_29_gram579_run0 : Option (Grid 12) := box12112_29_gram579_run0Rows.map Grid.ofRows
private theorem box12112_29_gram579_run0_eq : (box12112_29_gram578_left.bind (run row12112Orientation.signs 7 0x9182928672837183658286328132)) = box12112_29_gram579_run0 := by decide +kernel

private theorem box12112_29_gram579_run : box12112_29_gram578_left.bind (run row12112Orientation.signs 7 0x9182928672837183658286328132) = box12112_29_gram579_run0 :=
  box12112_29_gram579_run0_eq

private def box12112_29_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram579_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram579_left : Option (Grid 12) := box12112_29_gram579_leftRows.map Grid.ofRows
private theorem box12112_29_gram579_left_eq : splitChild? row12112Orientation.signs box12112_29_gram579_run0 0 0 2 3 (84544481987589) false = box12112_29_gram579_left := by decide +kernel

private def box12112_29_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram579_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram579_right : Option (Grid 12) := box12112_29_gram579_rightRows.map Grid.ofRows
private theorem box12112_29_gram579_right_eq : splitChild? row12112Orientation.signs box12112_29_gram579_run0 0 0 2 3 (84544481987589) true = box12112_29_gram579_right := by decide +kernel

private def box12112_29_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram579_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153828632813261322130))).map Grid.toRows)
private def box12112_29_gram580_run0 : Option (Grid 12) := box12112_29_gram580_run0Rows.map Grid.ofRows
private theorem box12112_29_gram580_run0_eq : (box12112_29_gram579_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153828632813261322130)) = box12112_29_gram580_run0 := by decide +kernel

private theorem box12112_29_gram580_run : box12112_29_gram579_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153828632813261322130) = box12112_29_gram580_run0 :=
  box12112_29_gram580_run0_eq

def box12112_29_gram580 : Tree 12 := .close 11 0x61949184648384534381846153828632813261322130
private theorem box12112_29_gram580_checked : box12112_29_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram580_run (by decide +kernel)

private def box12112_29_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram579_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130))).map Grid.toRows)
private def box12112_29_gram581_run0 : Option (Grid 12) := box12112_29_gram581_run0Rows.map Grid.ofRows
private theorem box12112_29_gram581_run0_eq : (box12112_29_gram579_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130)) = box12112_29_gram581_run0 := by decide +kernel

private theorem box12112_29_gram581_run : box12112_29_gram579_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130) = box12112_29_gram581_run0 :=
  box12112_29_gram581_run0_eq

def box12112_29_gram581 : Tree 12 := .close 17 0x43626432428142518431432143104210549651829562653281325132927140212130
private theorem box12112_29_gram581_checked : box12112_29_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram581_run (by decide +kernel)

def box12112_29_gram579 : Tree 12 := .split 7 0x9182928672837183658286328132 2 3 (84544481987589) box12112_29_gram580 box12112_29_gram581
private theorem box12112_29_gram579_checked : box12112_29_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram579_run box12112_29_gram579_left_eq box12112_29_gram579_right_eq box12112_29_gram580_checked box12112_29_gram581_checked

private def box12112_29_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram578_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_29_gram582_run0 : Option (Grid 12) := box12112_29_gram582_run0Rows.map Grid.ofRows
private theorem box12112_29_gram582_run0_eq : (box12112_29_gram578_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_29_gram582_run0 := by decide +kernel

private theorem box12112_29_gram582_run : box12112_29_gram578_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_29_gram582_run0 :=
  box12112_29_gram582_run0_eq

private def box12112_29_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram582_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram582_left : Option (Grid 12) := box12112_29_gram582_leftRows.map Grid.ofRows
private theorem box12112_29_gram582_left_eq : splitChild? row12112Orientation.signs box12112_29_gram582_run0 0 0 2 3 (84544481987589) false = box12112_29_gram582_left := by decide +kernel

private def box12112_29_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram582_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram582_right : Option (Grid 12) := box12112_29_gram582_rightRows.map Grid.ofRows
private theorem box12112_29_gram582_right_eq : splitChild? row12112Orientation.signs box12112_29_gram582_run0 0 0 2 3 (84544481987589) true = box12112_29_gram582_right := by decide +kernel

private def box12112_29_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram582_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_29_gram583_run0 : Option (Grid 12) := box12112_29_gram583_run0Rows.map Grid.ofRows
private theorem box12112_29_gram583_run0_eq : (box12112_29_gram582_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_29_gram583_run0 := by decide +kernel

private theorem box12112_29_gram583_run : box12112_29_gram582_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_29_gram583_run0 :=
  box12112_29_gram583_run0_eq

def box12112_29_gram583 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_29_gram583_checked : box12112_29_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram582_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram583_run (by decide +kernel)

private def box12112_29_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram582_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130))).map Grid.toRows)
private def box12112_29_gram584_run0 : Option (Grid 12) := box12112_29_gram584_run0Rows.map Grid.ofRows
private theorem box12112_29_gram584_run0_eq : (box12112_29_gram582_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130)) = box12112_29_gram584_run0 := by decide +kernel

private theorem box12112_29_gram584_run : box12112_29_gram582_right.bind (run row12112Orientation.signs 11 0x61949184648384535382918286326132438184212130) = box12112_29_gram584_run0 :=
  box12112_29_gram584_run0_eq

def box12112_29_gram584 : Tree 12 := .close 11 0x61949184648384535382918286326132438184212130
private theorem box12112_29_gram584_checked : box12112_29_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram584_run (by decide +kernel)

def box12112_29_gram582 : Tree 12 := .split 2 0x42858132 2 3 (84544481987589) box12112_29_gram583 box12112_29_gram584
private theorem box12112_29_gram582_checked : box12112_29_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram582_run box12112_29_gram582_left_eq box12112_29_gram582_right_eq box12112_29_gram583_checked box12112_29_gram584_checked

def box12112_29_gram578 : Tree 12 := .split 2 0x86737632 2 8 (-85577842500924) box12112_29_gram579 box12112_29_gram582
private theorem box12112_29_gram578_checked : box12112_29_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram578_run box12112_29_gram578_left_eq box12112_29_gram578_right_eq box12112_29_gram579_checked box12112_29_gram582_checked

def box12112_29_gram570 : Tree 12 := .split 9 0x817371325120421072837263506360322130 3 6 (-13858654528021) box12112_29_gram571 box12112_29_gram578
private theorem box12112_29_gram570_checked : box12112_29_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram570_run box12112_29_gram570_left_eq box12112_29_gram570_right_eq box12112_29_gram571_checked box12112_29_gram578_checked

def box12112_29_gram560 : Tree 12 := .split 1 0x4285 2 3 (76656288084196) box12112_29_gram561 box12112_29_gram570
private theorem box12112_29_gram560_checked : box12112_29_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram532_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram560_run box12112_29_gram560_left_eq box12112_29_gram560_right_eq box12112_29_gram561_checked box12112_29_gram570_checked

def box12112_29_gram532 : Tree 12 := .split 1 0x7263 2 8 (-96827986068340) box12112_29_gram533 box12112_29_gram560
theorem box12112_29_gram532_checked : box12112_29_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram532_run box12112_29_gram532_left_eq box12112_29_gram532_right_eq box12112_29_gram533_checked box12112_29_gram560_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
