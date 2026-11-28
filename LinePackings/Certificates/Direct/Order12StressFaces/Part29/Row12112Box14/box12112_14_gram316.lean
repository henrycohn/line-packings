module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram315_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_14_gram316_run0 : Option (Grid 12) := box12112_14_gram316_run0Rows.map Grid.ofRows
private theorem box12112_14_gram316_run0_eq : (box12112_14_gram315_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_14_gram316_run0 := by decide +kernel

private theorem box12112_14_gram316_run : box12112_14_gram315_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_14_gram316_run0 :=
  box12112_14_gram316_run0_eq

private def box12112_14_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram316_run0 0 0 3 6 (-8825760515265) false).map Grid.toRows)
private def box12112_14_gram316_left : Option (Grid 12) := box12112_14_gram316_leftRows.map Grid.ofRows
private theorem box12112_14_gram316_left_eq : splitChild? row12112Orientation.signs box12112_14_gram316_run0 0 0 3 6 (-8825760515265) false = box12112_14_gram316_left := by decide +kernel

private def box12112_14_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram316_run0 0 0 3 6 (-8825760515265) true).map Grid.toRows)
private def box12112_14_gram316_right : Option (Grid 12) := box12112_14_gram316_rightRows.map Grid.ofRows
private theorem box12112_14_gram316_right_eq : splitChild? row12112Orientation.signs box12112_14_gram316_run0 0 0 3 6 (-8825760515265) true = box12112_14_gram316_right := by decide +kernel

private def box12112_14_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram316_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132))).map Grid.toRows)
private def box12112_14_gram317_run0 : Option (Grid 12) := box12112_14_gram317_run0Rows.map Grid.ofRows
private theorem box12112_14_gram317_run0_eq : (box12112_14_gram316_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132)) = box12112_14_gram317_run0 := by decide +kernel

private theorem box12112_14_gram317_run : box12112_14_gram316_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132) = box12112_14_gram317_run0 :=
  box12112_14_gram317_run0_eq

private def box12112_14_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram317_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram317_left : Option (Grid 12) := box12112_14_gram317_leftRows.map Grid.ofRows
private theorem box12112_14_gram317_left_eq : splitChild? row12112Orientation.signs box12112_14_gram317_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram317_left := by decide +kernel

private def box12112_14_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram317_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram317_right : Option (Grid 12) := box12112_14_gram317_rightRows.map Grid.ofRows
private theorem box12112_14_gram317_right_eq : splitChild? row12112Orientation.signs box12112_14_gram317_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram317_right := by decide +kernel

private def box12112_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram317_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182a152b532b132813251322130a2b832b853869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283))).map Grid.toRows)
private def box12112_14_gram318_run0 : Option (Grid 12) := box12112_14_gram318_run0Rows.map Grid.ofRows
private theorem box12112_14_gram318_run0_eq : (box12112_14_gram317_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182a152b532b132813251322130a2b832b853869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283)) = box12112_14_gram318_run0 := by decide +kernel

private def box12112_14_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram318_run0.bind (run row12112Orientation.signs 12 0xb1a5a1949182a152b532b132813251322130a2b832b85386))).map Grid.toRows)
private def box12112_14_gram318_run32 : Option (Grid 12) := box12112_14_gram318_run32Rows.map Grid.ofRows
private theorem box12112_14_gram318_run32_eq : (box12112_14_gram318_run0.bind (run row12112Orientation.signs 12 0xb1a5a1949182a152b532b132813251322130a2b832b85386)) = box12112_14_gram318_run32 := by decide +kernel

private theorem box12112_14_gram318_run : box12112_14_gram317_left.bind (run row12112Orientation.signs 44 0xb1a5a1949182a152b532b132813251322130a2b832b853869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283) = box12112_14_gram318_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5a1949182a152b532b132813251322130a2b832b853869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283 box12112_14_gram318_run0_eq (box12112_14_gram318_run32_eq)

def box12112_14_gram318 : Tree 12 := .close 44 0xb1a5a1949182a152b532b132813251322130a2b832b853869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283
private theorem box12112_14_gram318_checked : box12112_14_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram318_run (by decide +kernel)

private def box12112_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram317_right.bind (run row12112Orientation.signs 5 0x863263b7768363828632))).map Grid.toRows)
private def box12112_14_gram319_run0 : Option (Grid 12) := box12112_14_gram319_run0Rows.map Grid.ofRows
private theorem box12112_14_gram319_run0_eq : (box12112_14_gram317_right.bind (run row12112Orientation.signs 5 0x863263b7768363828632)) = box12112_14_gram319_run0 := by decide +kernel

private theorem box12112_14_gram319_run : box12112_14_gram317_right.bind (run row12112Orientation.signs 5 0x863263b7768363828632) = box12112_14_gram319_run0 :=
  box12112_14_gram319_run0_eq

def box12112_14_gram319 : Tree 12 := .close 5 0x863263b7768363828632
private theorem box12112_14_gram319_checked : box12112_14_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram319_run (by decide +kernel)

def box12112_14_gram317 : Tree 12 := .split 7 0x5183813276837263816386326132 2 8 (-90676120585679) box12112_14_gram318 box12112_14_gram319
private theorem box12112_14_gram317_checked : box12112_14_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram317_run box12112_14_gram317_left_eq box12112_14_gram317_right_eq box12112_14_gram318_checked box12112_14_gram319_checked

private def box12112_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram316_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1826532b132813251322130a2b832b8b3875386a8b5a26582b3b873b563b2635163b8326532b387b873b863b263b3875386b873b173b863b3767683816386325162865265326132))).map Grid.toRows)
private def box12112_14_gram320_run0 : Option (Grid 12) := box12112_14_gram320_run0Rows.map Grid.ofRows
private theorem box12112_14_gram320_run0_eq : (box12112_14_gram316_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1826532b132813251322130a2b832b8b3875386a8b5a26582b3b873b563b2635163b8326532b387b873b863b263b3875386b873b173b863b3767683816386325162865265326132)) = box12112_14_gram320_run0 := by decide +kernel

private def box12112_14_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram320_run0.bind (run row12112Orientation.signs 6 0xb1a5b563a1826532b1328132))).map Grid.toRows)
private def box12112_14_gram320_run32 : Option (Grid 12) := box12112_14_gram320_run32Rows.map Grid.ofRows
private theorem box12112_14_gram320_run32_eq : (box12112_14_gram320_run0.bind (run row12112Orientation.signs 6 0xb1a5b563a1826532b1328132)) = box12112_14_gram320_run32 := by decide +kernel

private theorem box12112_14_gram320_run : box12112_14_gram316_right.bind (run row12112Orientation.signs 38 0xb1a5b563a1826532b132813251322130a2b832b8b3875386a8b5a26582b3b873b563b2635163b8326532b387b873b863b263b3875386b873b173b863b3767683816386325162865265326132) = box12112_14_gram320_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a5b563a1826532b132813251322130a2b832b8b3875386a8b5a26582b3b873b563b2635163b8326532b387b873b863b263b3875386b873b173b863b3767683816386325162865265326132 box12112_14_gram320_run0_eq (box12112_14_gram320_run32_eq)

def box12112_14_gram320 : Tree 12 := .close 38 0xb1a5b563a1826532b132813251322130a2b832b8b3875386a8b5a26582b3b873b563b2635163b8326532b387b873b863b263b3875386b873b173b863b3767683816386325162865265326132
private theorem box12112_14_gram320_checked : box12112_14_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram316_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram320_run (by decide +kernel)

def box12112_14_gram316 : Tree 12 := .split 3 0x865265322130 3 6 (-8825760515265) box12112_14_gram317 box12112_14_gram320
theorem box12112_14_gram316_checked : box12112_14_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram315_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram316_run box12112_14_gram316_left_eq box12112_14_gram316_right_eq box12112_14_gram317_checked box12112_14_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
