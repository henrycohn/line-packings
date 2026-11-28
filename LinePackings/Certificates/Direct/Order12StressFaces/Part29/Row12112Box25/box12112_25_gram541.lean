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
private def box12112_25_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram493_right.bind (run row12112Orientation.signs 2 0x51205063))).map Grid.toRows)
private def box12112_25_gram541_run0 : Option (Grid 12) := box12112_25_gram541_run0Rows.map Grid.ofRows
private theorem box12112_25_gram541_run0_eq : (box12112_25_gram493_right.bind (run row12112Orientation.signs 2 0x51205063)) = box12112_25_gram541_run0 := by decide +kernel

private theorem box12112_25_gram541_run : box12112_25_gram493_right.bind (run row12112Orientation.signs 2 0x51205063) = box12112_25_gram541_run0 :=
  box12112_25_gram541_run0_eq

private def box12112_25_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram541_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram541_left : Option (Grid 12) := box12112_25_gram541_leftRows.map Grid.ofRows
private theorem box12112_25_gram541_left_eq : splitChild? row12112Orientation.signs box12112_25_gram541_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram541_left := by decide +kernel

private def box12112_25_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram541_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram541_right : Option (Grid 12) := box12112_25_gram541_rightRows.map Grid.ofRows
private theorem box12112_25_gram541_right_eq : splitChild? row12112Orientation.signs box12112_25_gram541_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram541_right := by decide +kernel

private theorem box12112_25_gram542_run : box12112_25_gram541_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram541_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram541_left

private def box12112_25_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram541_left 0 0 2 3 (74874992685891) false).map Grid.toRows)
private def box12112_25_gram542_left : Option (Grid 12) := box12112_25_gram542_leftRows.map Grid.ofRows
private theorem box12112_25_gram542_left_eq : splitChild? row12112Orientation.signs box12112_25_gram541_left 0 0 2 3 (74874992685891) false = box12112_25_gram542_left := by decide +kernel

private def box12112_25_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram541_left 0 0 2 3 (74874992685891) true).map Grid.toRows)
private def box12112_25_gram542_right : Option (Grid 12) := box12112_25_gram542_rightRows.map Grid.ofRows
private theorem box12112_25_gram542_right_eq : splitChild? row12112Orientation.signs box12112_25_gram541_left 0 0 2 3 (74874992685891) true = box12112_25_gram542_right := by decide +kernel

private def box12112_25_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram542_left.bind (run row12112Orientation.signs 5 0x86528152653251322130))).map Grid.toRows)
private def box12112_25_gram543_run0 : Option (Grid 12) := box12112_25_gram543_run0Rows.map Grid.ofRows
private theorem box12112_25_gram543_run0_eq : (box12112_25_gram542_left.bind (run row12112Orientation.signs 5 0x86528152653251322130)) = box12112_25_gram543_run0 := by decide +kernel

private theorem box12112_25_gram543_run : box12112_25_gram542_left.bind (run row12112Orientation.signs 5 0x86528152653251322130) = box12112_25_gram543_run0 :=
  box12112_25_gram543_run0_eq

private def box12112_25_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram543_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram543_left : Option (Grid 12) := box12112_25_gram543_leftRows.map Grid.ofRows
private theorem box12112_25_gram543_left_eq : splitChild? row12112Orientation.signs box12112_25_gram543_run0 0 0 3 6 (7877775931097) false = box12112_25_gram543_left := by decide +kernel

private def box12112_25_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram543_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram543_right : Option (Grid 12) := box12112_25_gram543_rightRows.map Grid.ofRows
private theorem box12112_25_gram543_right_eq : splitChild? row12112Orientation.signs box12112_25_gram543_run0 0 0 3 6 (7877775931097) true = box12112_25_gram543_right := by decide +kernel

private def box12112_25_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram543_left.bind (run row12112Orientation.signs 3 0x72637683b162))).map Grid.toRows)
private def box12112_25_gram544_run0 : Option (Grid 12) := box12112_25_gram544_run0Rows.map Grid.ofRows
private theorem box12112_25_gram544_run0_eq : (box12112_25_gram543_left.bind (run row12112Orientation.signs 3 0x72637683b162)) = box12112_25_gram544_run0 := by decide +kernel

private theorem box12112_25_gram544_run : box12112_25_gram543_left.bind (run row12112Orientation.signs 3 0x72637683b162) = box12112_25_gram544_run0 :=
  box12112_25_gram544_run0_eq

private def box12112_25_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram544_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram544_left : Option (Grid 12) := box12112_25_gram544_leftRows.map Grid.ofRows
private theorem box12112_25_gram544_left_eq : splitChild? row12112Orientation.signs box12112_25_gram544_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram544_left := by decide +kernel

private def box12112_25_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram544_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram544_right : Option (Grid 12) := box12112_25_gram544_rightRows.map Grid.ofRows
private theorem box12112_25_gram544_right_eq : splitChild? row12112Orientation.signs box12112_25_gram544_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram544_right := by decide +kernel

private def box12112_25_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram544_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2638152513272835382))).map Grid.toRows)
private def box12112_25_gram545_run0 : Option (Grid 12) := box12112_25_gram545_run0Rows.map Grid.ofRows
private theorem box12112_25_gram545_run0_eq : (box12112_25_gram544_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2638152513272835382)) = box12112_25_gram545_run0 := by decide +kernel

private theorem box12112_25_gram545_run : box12112_25_gram544_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2638152513272835382) = box12112_25_gram545_run0 :=
  box12112_25_gram545_run0_eq

private def box12112_25_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram545_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram545_left : Option (Grid 12) := box12112_25_gram545_leftRows.map Grid.ofRows
private theorem box12112_25_gram545_left_eq : splitChild? row12112Orientation.signs box12112_25_gram545_run0 0 0 2 3 (66918324630089) false = box12112_25_gram545_left := by decide +kernel

private def box12112_25_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram545_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram545_right : Option (Grid 12) := box12112_25_gram545_rightRows.map Grid.ofRows
private theorem box12112_25_gram545_right_eq : splitChild? row12112Orientation.signs box12112_25_gram545_run0 0 0 2 3 (66918324630089) true = box12112_25_gram545_right := by decide +kernel

private def box12112_25_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram545_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3726532813271322130))).map Grid.toRows)
private def box12112_25_gram546_run0 : Option (Grid 12) := box12112_25_gram546_run0Rows.map Grid.ofRows
private theorem box12112_25_gram546_run0_eq : (box12112_25_gram545_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3726532813271322130)) = box12112_25_gram546_run0 := by decide +kernel

private theorem box12112_25_gram546_run : box12112_25_gram545_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182b3726532813271322130) = box12112_25_gram546_run0 :=
  box12112_25_gram546_run0_eq

def box12112_25_gram546 : Tree 12 := .close 13 0x21b7b1a5a1947283b563538291825182b3726532813271322130
private theorem box12112_25_gram546_checked : box12112_25_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram546_run (by decide +kernel)

private def box12112_25_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram545_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130))).map Grid.toRows)
private def box12112_25_gram547_run0 : Option (Grid 12) := box12112_25_gram547_run0Rows.map Grid.ofRows
private theorem box12112_25_gram547_run0_eq : (box12112_25_gram545_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130)) = box12112_25_gram547_run0 := by decide +kernel

private theorem box12112_25_gram547_run : box12112_25_gram545_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130) = box12112_25_gram547_run0 :=
  box12112_25_gram547_run0_eq

def box12112_25_gram547 : Tree 12 := .close 20 0x321021b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130
private theorem box12112_25_gram547_checked : box12112_25_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram547_run (by decide +kernel)

def box12112_25_gram545 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b2638152513272835382 2 3 (66918324630089) box12112_25_gram546 box12112_25_gram547
private theorem box12112_25_gram545_checked : box12112_25_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram545_run box12112_25_gram545_left_eq box12112_25_gram545_right_eq box12112_25_gram546_checked box12112_25_gram547_checked

private def box12112_25_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram544_right.bind (run row12112Orientation.signs 6 0xb263b3767683728353828632))).map Grid.toRows)
private def box12112_25_gram548_run0 : Option (Grid 12) := box12112_25_gram548_run0Rows.map Grid.ofRows
private theorem box12112_25_gram548_run0_eq : (box12112_25_gram544_right.bind (run row12112Orientation.signs 6 0xb263b3767683728353828632)) = box12112_25_gram548_run0 := by decide +kernel

private theorem box12112_25_gram548_run : box12112_25_gram544_right.bind (run row12112Orientation.signs 6 0xb263b3767683728353828632) = box12112_25_gram548_run0 :=
  box12112_25_gram548_run0_eq

private def box12112_25_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram548_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram548_left : Option (Grid 12) := box12112_25_gram548_leftRows.map Grid.ofRows
private theorem box12112_25_gram548_left_eq : splitChild? row12112Orientation.signs box12112_25_gram548_run0 0 0 2 3 (66918324630089) false = box12112_25_gram548_left := by decide +kernel

private def box12112_25_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram548_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram548_right : Option (Grid 12) := box12112_25_gram548_rightRows.map Grid.ofRows
private theorem box12112_25_gram548_right_eq : splitChild? row12112Orientation.signs box12112_25_gram548_run0 0 0 2 3 (66918324630089) true = box12112_25_gram548_right := by decide +kernel

private def box12112_25_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram548_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b26391825182b372653281322130))).map Grid.toRows)
private def box12112_25_gram549_run0 : Option (Grid 12) := box12112_25_gram549_run0Rows.map Grid.ofRows
private theorem box12112_25_gram549_run0_eq : (box12112_25_gram548_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b26391825182b372653281322130)) = box12112_25_gram549_run0 := by decide +kernel

private theorem box12112_25_gram549_run : box12112_25_gram548_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b26391825182b372653281322130) = box12112_25_gram549_run0 :=
  box12112_25_gram549_run0_eq

def box12112_25_gram549 : Tree 12 := .close 12 0x21b7b1a5a1947183b563b26391825182b372653281322130
private theorem box12112_25_gram549_checked : box12112_25_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram548_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram549_run (by decide +kernel)

private def box12112_25_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram548_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130))).map Grid.toRows)
private def box12112_25_gram550_run0 : Option (Grid 12) := box12112_25_gram550_run0Rows.map Grid.ofRows
private theorem box12112_25_gram550_run0_eq : (box12112_25_gram548_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130)) = box12112_25_gram550_run0 := by decide +kernel

private theorem box12112_25_gram550_run : box12112_25_gram548_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130) = box12112_25_gram550_run0 :=
  box12112_25_gram550_run0_eq

def box12112_25_gram550 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b26391825182b3726532813251322130
private theorem box12112_25_gram550_checked : box12112_25_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram548_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram550_run (by decide +kernel)

def box12112_25_gram548 : Tree 12 := .split 6 0xb263b3767683728353828632 2 3 (66918324630089) box12112_25_gram549 box12112_25_gram550
private theorem box12112_25_gram548_checked : box12112_25_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram544_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram548_run box12112_25_gram548_left_eq box12112_25_gram548_right_eq box12112_25_gram549_checked box12112_25_gram550_checked

def box12112_25_gram544 : Tree 12 := .split 3 0x72637683b162 2 8 (-106521794291262) box12112_25_gram545 box12112_25_gram548
private theorem box12112_25_gram544_checked : box12112_25_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram544_run box12112_25_gram544_left_eq box12112_25_gram544_right_eq box12112_25_gram545_checked box12112_25_gram548_checked

private def box12112_25_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram543_right.bind (run row12112Orientation.signs 4 0x7263768386526532))).map Grid.toRows)
private def box12112_25_gram551_run0 : Option (Grid 12) := box12112_25_gram551_run0Rows.map Grid.ofRows
private theorem box12112_25_gram551_run0_eq : (box12112_25_gram543_right.bind (run row12112Orientation.signs 4 0x7263768386526532)) = box12112_25_gram551_run0 := by decide +kernel

private theorem box12112_25_gram551_run : box12112_25_gram543_right.bind (run row12112Orientation.signs 4 0x7263768386526532) = box12112_25_gram551_run0 :=
  box12112_25_gram551_run0_eq

private def box12112_25_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram551_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram551_left : Option (Grid 12) := box12112_25_gram551_leftRows.map Grid.ofRows
private theorem box12112_25_gram551_left_eq : splitChild? row12112Orientation.signs box12112_25_gram551_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram551_left := by decide +kernel

private def box12112_25_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram551_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram551_right : Option (Grid 12) := box12112_25_gram551_rightRows.map Grid.ofRows
private theorem box12112_25_gram551_right_eq : splitChild? row12112Orientation.signs box12112_25_gram551_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram551_right := by decide +kernel

private def box12112_25_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram551_left.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b372b832b263b372b263b372b263b372518281328173b2636532713272835382))).map Grid.toRows)
private def box12112_25_gram552_run0 : Option (Grid 12) := box12112_25_gram552_run0Rows.map Grid.ofRows
private theorem box12112_25_gram552_run0_eq : (box12112_25_gram551_left.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b372b832b263b372b263b372b263b372518281328173b2636532713272835382)) = box12112_25_gram552_run0 := by decide +kernel

private theorem box12112_25_gram552_run : box12112_25_gram551_left.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b372b832b263b372b263b372b263b372518281328173b2636532713272835382) = box12112_25_gram552_run0 :=
  box12112_25_gram552_run0_eq

private def box12112_25_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram552_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram552_left : Option (Grid 12) := box12112_25_gram552_leftRows.map Grid.ofRows
private theorem box12112_25_gram552_left_eq : splitChild? row12112Orientation.signs box12112_25_gram552_run0 0 0 2 3 (66918324630089) false = box12112_25_gram552_left := by decide +kernel

private def box12112_25_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram552_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram552_right : Option (Grid 12) := box12112_25_gram552_rightRows.map Grid.ofRows
private theorem box12112_25_gram552_right_eq : splitChild? row12112Orientation.signs box12112_25_gram552_run0 0 0 2 3 (66918324630089) true = box12112_25_gram552_right := by decide +kernel

private def box12112_25_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram552_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182a1528132713251322130))).map Grid.toRows)
private def box12112_25_gram553_run0 : Option (Grid 12) := box12112_25_gram553_run0Rows.map Grid.ofRows
private theorem box12112_25_gram553_run0_eq : (box12112_25_gram552_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182a1528132713251322130)) = box12112_25_gram553_run0 := by decide +kernel

private theorem box12112_25_gram553_run : box12112_25_gram552_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563538291825182a1528132713251322130) = box12112_25_gram553_run0 :=
  box12112_25_gram553_run0_eq

def box12112_25_gram553 : Tree 12 := .close 13 0x21b7b1a5a1947283b563538291825182a1528132713251322130
private theorem box12112_25_gram553_checked : box12112_25_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram553_run (by decide +kernel)

private def box12112_25_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram552_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b5639362a152653281327132513292712130))).map Grid.toRows)
private def box12112_25_gram554_run0 : Option (Grid 12) := box12112_25_gram554_run0Rows.map Grid.ofRows
private theorem box12112_25_gram554_run0_eq : (box12112_25_gram552_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b5639362a152653281327132513292712130)) = box12112_25_gram554_run0 := by decide +kernel

private theorem box12112_25_gram554_run : box12112_25_gram552_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b5639362a152653281327132513292712130) = box12112_25_gram554_run0 :=
  box12112_25_gram554_run0_eq

def box12112_25_gram554 : Tree 12 := .close 14 0x21b7b1a5a19472839183b5639362a152653281327132513292712130
private theorem box12112_25_gram554_checked : box12112_25_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram554_run (by decide +kernel)

def box12112_25_gram552 : Tree 12 := .split 20 0xa285a8b5b873b563b372b832b263b372b263b372b263b372518281328173b2636532713272835382 2 3 (66918324630089) box12112_25_gram553 box12112_25_gram554
private theorem box12112_25_gram552_checked : box12112_25_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram552_run box12112_25_gram552_left_eq box12112_25_gram552_right_eq box12112_25_gram553_checked box12112_25_gram554_checked

private def box12112_25_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram551_right.bind (run row12112Orientation.signs 29 0x43626432423143214310421043b24031b26343b24251b38754969586b873b863b263b37265325386b263b372b276428576837283518286328132))).map Grid.toRows)
private def box12112_25_gram555_run0 : Option (Grid 12) := box12112_25_gram555_run0Rows.map Grid.ofRows
private theorem box12112_25_gram555_run0_eq : (box12112_25_gram551_right.bind (run row12112Orientation.signs 29 0x43626432423143214310421043b24031b26343b24251b38754969586b873b863b263b37265325386b263b372b276428576837283518286328132)) = box12112_25_gram555_run0 := by decide +kernel

private theorem box12112_25_gram555_run : box12112_25_gram551_right.bind (run row12112Orientation.signs 29 0x43626432423143214310421043b24031b26343b24251b38754969586b873b863b263b37265325386b263b372b276428576837283518286328132) = box12112_25_gram555_run0 :=
  box12112_25_gram555_run0_eq

def box12112_25_gram555 : Tree 12 := .close 29 0x43626432423143214310421043b24031b26343b24251b38754969586b873b863b263b37265325386b263b372b276428576837283518286328132
private theorem box12112_25_gram555_checked : box12112_25_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram555_run (by decide +kernel)

def box12112_25_gram551 : Tree 12 := .split 4 0x7263768386526532 2 8 (-106521794291262) box12112_25_gram552 box12112_25_gram555
private theorem box12112_25_gram551_checked : box12112_25_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram543_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram551_run box12112_25_gram551_left_eq box12112_25_gram551_right_eq box12112_25_gram552_checked box12112_25_gram555_checked

def box12112_25_gram543 : Tree 12 := .split 5 0x86528152653251322130 3 6 (7877775931097) box12112_25_gram544 box12112_25_gram551
private theorem box12112_25_gram543_checked : box12112_25_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram543_run box12112_25_gram543_left_eq box12112_25_gram543_right_eq box12112_25_gram544_checked box12112_25_gram551_checked

private def box12112_25_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram542_right.bind (run row12112Orientation.signs 4 0x9271728372302130))).map Grid.toRows)
private def box12112_25_gram556_run0 : Option (Grid 12) := box12112_25_gram556_run0Rows.map Grid.ofRows
private theorem box12112_25_gram556_run0_eq : (box12112_25_gram542_right.bind (run row12112Orientation.signs 4 0x9271728372302130)) = box12112_25_gram556_run0 := by decide +kernel

private theorem box12112_25_gram556_run : box12112_25_gram542_right.bind (run row12112Orientation.signs 4 0x9271728372302130) = box12112_25_gram556_run0 :=
  box12112_25_gram556_run0_eq

private def box12112_25_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram556_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram556_left : Option (Grid 12) := box12112_25_gram556_leftRows.map Grid.ofRows
private theorem box12112_25_gram556_left_eq : splitChild? row12112Orientation.signs box12112_25_gram556_run0 0 0 3 6 (7877775931097) false = box12112_25_gram556_left := by decide +kernel

private def box12112_25_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram556_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram556_right : Option (Grid 12) := box12112_25_gram556_rightRows.map Grid.ofRows
private theorem box12112_25_gram556_right_eq : splitChild? row12112Orientation.signs box12112_25_gram556_run0 0 0 3 6 (7877775931097) true = box12112_25_gram556_right := by decide +kernel

private def box12112_25_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram556_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032))).map Grid.toRows)
private def box12112_25_gram557_run0 : Option (Grid 12) := box12112_25_gram557_run0Rows.map Grid.ofRows
private theorem box12112_25_gram557_run0_eq : (box12112_25_gram556_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032)) = box12112_25_gram557_run0 := by decide +kernel

private theorem box12112_25_gram557_run : box12112_25_gram556_left.bind (run row12112Orientation.signs 7 0x7063902176838673936286326032) = box12112_25_gram557_run0 :=
  box12112_25_gram557_run0_eq

private def box12112_25_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram557_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram557_left : Option (Grid 12) := box12112_25_gram557_leftRows.map Grid.ofRows
private theorem box12112_25_gram557_left_eq : splitChild? row12112Orientation.signs box12112_25_gram557_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram557_left := by decide +kernel

private def box12112_25_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram557_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram557_right : Option (Grid 12) := box12112_25_gram557_rightRows.map Grid.ofRows
private theorem box12112_25_gram557_right_eq : splitChild? row12112Orientation.signs box12112_25_gram557_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram557_right := by decide +kernel

private def box12112_25_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram557_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132))).map Grid.toRows)
private def box12112_25_gram558_run0 : Option (Grid 12) := box12112_25_gram558_run0Rows.map Grid.ofRows
private theorem box12112_25_gram558_run0_eq : (box12112_25_gram557_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132)) = box12112_25_gram558_run0 := by decide +kernel

private theorem box12112_25_gram558_run : box12112_25_gram557_left.bind (run row12112Orientation.signs 7 0x9071918370637683728386328132) = box12112_25_gram558_run0 :=
  box12112_25_gram558_run0_eq

private def box12112_25_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram558_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram558_left : Option (Grid 12) := box12112_25_gram558_leftRows.map Grid.ofRows
private theorem box12112_25_gram558_left_eq : splitChild? row12112Orientation.signs box12112_25_gram558_run0 0 0 2 3 (82831660741693) false = box12112_25_gram558_left := by decide +kernel

private def box12112_25_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram558_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram558_right : Option (Grid 12) := box12112_25_gram558_rightRows.map Grid.ofRows
private theorem box12112_25_gram558_right_eq : splitChild? row12112Orientation.signs box12112_25_gram558_run0 0 0 2 3 (82831660741693) true = box12112_25_gram558_right := by decide +kernel

private def box12112_25_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram558_left.bind (run row12112Orientation.signs 25 0x6321619881969183816386929362927192867285918371838163752186907283938293629062813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram559_run0 : Option (Grid 12) := box12112_25_gram559_run0Rows.map Grid.ofRows
private theorem box12112_25_gram559_run0_eq : (box12112_25_gram558_left.bind (run row12112Orientation.signs 25 0x6321619881969183816386929362927192867285918371838163752186907283938293629062813261325132603292712130)) = box12112_25_gram559_run0 := by decide +kernel

private theorem box12112_25_gram559_run : box12112_25_gram558_left.bind (run row12112Orientation.signs 25 0x6321619881969183816386929362927192867285918371838163752186907283938293629062813261325132603292712130) = box12112_25_gram559_run0 :=
  box12112_25_gram559_run0_eq

def box12112_25_gram559 : Tree 12 := .close 25 0x6321619881969183816386929362927192867285918371838163752186907283938293629062813261325132603292712130
private theorem box12112_25_gram559_checked : box12112_25_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram558_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram559_run (by decide +kernel)

private def box12112_25_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram558_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_25_gram560_run0 : Option (Grid 12) := box12112_25_gram560_run0Rows.map Grid.ofRows
private theorem box12112_25_gram560_run0_eq : (box12112_25_gram558_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_25_gram560_run0 := by decide +kernel

private theorem box12112_25_gram560_run : box12112_25_gram558_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_25_gram560_run0 :=
  box12112_25_gram560_run0_eq

def box12112_25_gram560 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_25_gram560_checked : box12112_25_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram560_run (by decide +kernel)

def box12112_25_gram558 : Tree 12 := .split 7 0x9071918370637683728386328132 2 3 (82831660741693) box12112_25_gram559 box12112_25_gram560
private theorem box12112_25_gram558_checked : box12112_25_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram558_run box12112_25_gram558_left_eq box12112_25_gram558_right_eq box12112_25_gram559_checked box12112_25_gram560_checked

private def box12112_25_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram557_right.bind (run row12112Orientation.signs 3 0x907191838132))).map Grid.toRows)
private def box12112_25_gram561_run0 : Option (Grid 12) := box12112_25_gram561_run0Rows.map Grid.ofRows
private theorem box12112_25_gram561_run0_eq : (box12112_25_gram557_right.bind (run row12112Orientation.signs 3 0x907191838132)) = box12112_25_gram561_run0 := by decide +kernel

private theorem box12112_25_gram561_run : box12112_25_gram557_right.bind (run row12112Orientation.signs 3 0x907191838132) = box12112_25_gram561_run0 :=
  box12112_25_gram561_run0_eq

private def box12112_25_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram561_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram561_left : Option (Grid 12) := box12112_25_gram561_leftRows.map Grid.ofRows
private theorem box12112_25_gram561_left_eq : splitChild? row12112Orientation.signs box12112_25_gram561_run0 0 0 2 3 (82831660741693) false = box12112_25_gram561_left := by decide +kernel

private def box12112_25_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram561_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram561_right : Option (Grid 12) := box12112_25_gram561_rightRows.map Grid.ofRows
private theorem box12112_25_gram561_right_eq : splitChild? row12112Orientation.signs box12112_25_gram561_run0 0 0 2 3 (82831660741693) true = box12112_25_gram561_right := by decide +kernel

private def box12112_25_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram561_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182b3729286b263b372b1628632653271327283b2637263538251828652653281322130))).map Grid.toRows)
private def box12112_25_gram562_run0 : Option (Grid 12) := box12112_25_gram562_run0Rows.map Grid.ofRows
private theorem box12112_25_gram562_run0_eq : (box12112_25_gram561_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182b3729286b263b372b1628632653271327283b2637263538251828652653281322130)) = box12112_25_gram562_run0 := by decide +kernel

private theorem box12112_25_gram562_run : box12112_25_gram561_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b2639182b3729286b263b372b1628632653271327283b2637263538251828652653281322130) = box12112_25_gram562_run0 :=
  box12112_25_gram562_run0_eq

def box12112_25_gram562 : Tree 12 := .close 23 0x21b7b1a5a194b563b2639182b3729286b263b372b1628632653271327283b2637263538251828652653281322130
private theorem box12112_25_gram562_checked : box12112_25_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram562_run (by decide +kernel)

private def box12112_25_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram561_right.bind (run row12112Orientation.signs 27 0x849184618690619881969183869290829362906281329271928691837183816380638632869072839062865265328132613260322130))).map Grid.toRows)
private def box12112_25_gram563_run0 : Option (Grid 12) := box12112_25_gram563_run0Rows.map Grid.ofRows
private theorem box12112_25_gram563_run0_eq : (box12112_25_gram561_right.bind (run row12112Orientation.signs 27 0x849184618690619881969183869290829362906281329271928691837183816380638632869072839062865265328132613260322130)) = box12112_25_gram563_run0 := by decide +kernel

private theorem box12112_25_gram563_run : box12112_25_gram561_right.bind (run row12112Orientation.signs 27 0x849184618690619881969183869290829362906281329271928691837183816380638632869072839062865265328132613260322130) = box12112_25_gram563_run0 :=
  box12112_25_gram563_run0_eq

def box12112_25_gram563 : Tree 12 := .close 27 0x849184618690619881969183869290829362906281329271928691837183816380638632869072839062865265328132613260322130
private theorem box12112_25_gram563_checked : box12112_25_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram563_run (by decide +kernel)

def box12112_25_gram561 : Tree 12 := .split 3 0x907191838132 2 3 (82831660741693) box12112_25_gram562 box12112_25_gram563
private theorem box12112_25_gram561_checked : box12112_25_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram557_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram561_run box12112_25_gram561_left_eq box12112_25_gram561_right_eq box12112_25_gram562_checked box12112_25_gram563_checked

def box12112_25_gram557 : Tree 12 := .split 7 0x7063902176838673936286326032 2 8 (-106521794291262) box12112_25_gram558 box12112_25_gram561
private theorem box12112_25_gram557_checked : box12112_25_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram557_run box12112_25_gram557_left_eq box12112_25_gram557_right_eq box12112_25_gram558_checked box12112_25_gram561_checked

private def box12112_25_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram556_right.bind (run row12112Orientation.signs 6 0x726393629062865265326032))).map Grid.toRows)
private def box12112_25_gram564_run0 : Option (Grid 12) := box12112_25_gram564_run0Rows.map Grid.ofRows
private theorem box12112_25_gram564_run0_eq : (box12112_25_gram556_right.bind (run row12112Orientation.signs 6 0x726393629062865265326032)) = box12112_25_gram564_run0 := by decide +kernel

private theorem box12112_25_gram564_run : box12112_25_gram556_right.bind (run row12112Orientation.signs 6 0x726393629062865265326032) = box12112_25_gram564_run0 :=
  box12112_25_gram564_run0_eq

private def box12112_25_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram564_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram564_left : Option (Grid 12) := box12112_25_gram564_leftRows.map Grid.ofRows
private theorem box12112_25_gram564_left_eq : splitChild? row12112Orientation.signs box12112_25_gram564_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram564_left := by decide +kernel

private def box12112_25_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram564_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram564_right : Option (Grid 12) := box12112_25_gram564_rightRows.map Grid.ofRows
private theorem box12112_25_gram564_right_eq : splitChild? row12112Orientation.signs box12112_25_gram564_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram564_right := by decide +kernel

private def box12112_25_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram564_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_25_gram565_run0 : Option (Grid 12) := box12112_25_gram565_run0Rows.map Grid.ofRows
private theorem box12112_25_gram565_run0_eq : (box12112_25_gram564_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_25_gram565_run0 := by decide +kernel

private theorem box12112_25_gram565_run : box12112_25_gram564_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_25_gram565_run0 :=
  box12112_25_gram565_run0_eq

private def box12112_25_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram565_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram565_left : Option (Grid 12) := box12112_25_gram565_leftRows.map Grid.ofRows
private theorem box12112_25_gram565_left_eq : splitChild? row12112Orientation.signs box12112_25_gram565_run0 0 0 2 3 (82831660741693) false = box12112_25_gram565_left := by decide +kernel

private def box12112_25_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram565_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram565_right : Option (Grid 12) := box12112_25_gram565_rightRows.map Grid.ofRows
private theorem box12112_25_gram565_right_eq : splitChild? row12112Orientation.signs box12112_25_gram565_run0 0 0 2 3 (82831660741693) true = box12112_25_gram565_right := by decide +kernel

private def box12112_25_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram565_left.bind (run row12112Orientation.signs 32 0x619464818690648081638063849190714031869091837183806393629062928681639071869071838163806370634391927190718690768372839183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram566_run0 : Option (Grid 12) := box12112_25_gram566_run0Rows.map Grid.ofRows
private theorem box12112_25_gram566_run0_eq : (box12112_25_gram565_left.bind (run row12112Orientation.signs 32 0x619464818690648081638063849190714031869091837183806393629062928681639071869071838163806370634391927190718690768372839183718370639362906281528632813261325132603292712130)) = box12112_25_gram566_run0 := by decide +kernel

private def box12112_25_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram566_run0.bind (run row12112Orientation.signs 10 0x6194648186906480816380638491907140318690))).map Grid.toRows)
private def box12112_25_gram566_run32 : Option (Grid 12) := box12112_25_gram566_run32Rows.map Grid.ofRows
private theorem box12112_25_gram566_run32_eq : (box12112_25_gram566_run0.bind (run row12112Orientation.signs 10 0x6194648186906480816380638491907140318690)) = box12112_25_gram566_run32 := by decide +kernel

private theorem box12112_25_gram566_run : box12112_25_gram565_left.bind (run row12112Orientation.signs 42 0x619464818690648081638063849190714031869091837183806393629062928681639071869071838163806370634391927190718690768372839183718370639362906281528632813261325132603292712130) = box12112_25_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x619464818690648081638063849190714031869091837183806393629062928681639071869071838163806370634391927190718690768372839183718370639362906281528632813261325132603292712130 box12112_25_gram566_run0_eq (box12112_25_gram566_run32_eq)

def box12112_25_gram566 : Tree 12 := .close 42 0x619464818690648081638063849190714031869091837183806393629062928681639071869071838163806370634391927190718690768372839183718370639362906281528632813261325132603292712130
private theorem box12112_25_gram566_checked : box12112_25_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram566_run (by decide +kernel)

private def box12112_25_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram565_right.bind (run row12112Orientation.signs 17 0x98629261863161988196928691838163869093629062863281326132603292712130))).map Grid.toRows)
private def box12112_25_gram567_run0 : Option (Grid 12) := box12112_25_gram567_run0Rows.map Grid.ofRows
private theorem box12112_25_gram567_run0_eq : (box12112_25_gram565_right.bind (run row12112Orientation.signs 17 0x98629261863161988196928691838163869093629062863281326132603292712130)) = box12112_25_gram567_run0 := by decide +kernel

private theorem box12112_25_gram567_run : box12112_25_gram565_right.bind (run row12112Orientation.signs 17 0x98629261863161988196928691838163869093629062863281326132603292712130) = box12112_25_gram567_run0 :=
  box12112_25_gram567_run0_eq

def box12112_25_gram567 : Tree 12 := .close 17 0x98629261863161988196928691838163869093629062863281326132603292712130
private theorem box12112_25_gram567_checked : box12112_25_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram567_run (by decide +kernel)

def box12112_25_gram565 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (82831660741693) box12112_25_gram566 box12112_25_gram567
private theorem box12112_25_gram565_checked : box12112_25_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram565_run box12112_25_gram565_left_eq box12112_25_gram565_right_eq box12112_25_gram566_checked box12112_25_gram567_checked

private theorem box12112_25_gram568_run : box12112_25_gram564_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram564_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram564_right

private def box12112_25_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram564_right 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram568_left : Option (Grid 12) := box12112_25_gram568_leftRows.map Grid.ofRows
private theorem box12112_25_gram568_left_eq : splitChild? row12112Orientation.signs box12112_25_gram564_right 0 0 2 3 (82831660741693) false = box12112_25_gram568_left := by decide +kernel

private def box12112_25_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram564_right 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram568_right : Option (Grid 12) := box12112_25_gram568_rightRows.map Grid.ofRows
private theorem box12112_25_gram568_right_eq : splitChild? row12112Orientation.signs box12112_25_gram564_right 0 0 2 3 (82831660741693) true = box12112_25_gram568_right := by decide +kernel

private def box12112_25_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram568_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a194b263b372653271327283b263b1635382918251828132613251322130))).map Grid.toRows)
private def box12112_25_gram569_run0 : Option (Grid 12) := box12112_25_gram569_run0Rows.map Grid.ofRows
private theorem box12112_25_gram569_run0_eq : (box12112_25_gram568_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a194b263b372653271327283b263b1635382918251828132613251322130)) = box12112_25_gram569_run0 := by decide +kernel

private theorem box12112_25_gram569_run : box12112_25_gram568_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a194b263b372653271327283b263b1635382918251828132613251322130) = box12112_25_gram569_run0 :=
  box12112_25_gram569_run0_eq

def box12112_25_gram569 : Tree 12 := .close 20 0x21b7b1a5b563b263b372a194b263b372653271327283b263b1635382918251828132613251322130
private theorem box12112_25_gram569_checked : box12112_25_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram568_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram569_run (by decide +kernel)

private def box12112_25_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram568_right.bind (run row12112Orientation.signs 32 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a2519286b276a194768372837183b263726380637063a982518286328132a251a194768391839362b162865281526532513292717283538286328132613260322130))).map Grid.toRows)
private def box12112_25_gram570_run0 : Option (Grid 12) := box12112_25_gram570_run0Rows.map Grid.ofRows
private theorem box12112_25_gram570_run0_eq : (box12112_25_gram568_right.bind (run row12112Orientation.signs 32 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a2519286b276a194768372837183b263726380637063a982518286328132a251a194768391839362b162865281526532513292717283538286328132613260322130)) = box12112_25_gram570_run0 := by decide +kernel

private def box12112_25_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram570_run0.bind (run row12112Orientation.signs 32 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a251))).map Grid.toRows)
private def box12112_25_gram570_run32 : Option (Grid 12) := box12112_25_gram570_run32Rows.map Grid.ofRows
private theorem box12112_25_gram570_run32_eq : (box12112_25_gram570_run0.bind (run row12112Orientation.signs 32 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a251)) = box12112_25_gram570_run32 := by decide +kernel

private def box12112_25_gram570_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram570_run32.bind (run row12112Orientation.signs 15 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194))).map Grid.toRows)
private def box12112_25_gram570_run64 : Option (Grid 12) := box12112_25_gram570_run64Rows.map Grid.ofRows
private theorem box12112_25_gram570_run64_eq : (box12112_25_gram570_run32.bind (run row12112Orientation.signs 15 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194)) = box12112_25_gram570_run64 := by decide +kernel

private theorem box12112_25_gram570_run : box12112_25_gram568_right.bind (run row12112Orientation.signs 79 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a2519286b276a194768372837183b263726380637063a982518286328132a251a194768391839362b162865281526532513292717283538286328132613260322130) = box12112_25_gram570_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a2519286b276a194768372837183b263726380637063a982518286328132a251a194768391839362b162865281526532513292717283538286328132613260322130 box12112_25_gram570_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a251 box12112_25_gram570_run32_eq (box12112_25_gram570_run64_eq))

def box12112_25_gram570 : Tree 12 := .close 79 0xba63a65365828672b372763272b1b271a3218690a2b7a7b6a3b6b1a5a194a6b37683b563b2638063a653a9826582b372b17292719071a251a821a721a3218690a3b7a1949183b263a9829082b37293629062a3528032703292719071a2519286b276a194768372837183b263726380637063a982518286328132a251a194768391839362b162865281526532513292717283538286328132613260322130
private theorem box12112_25_gram570_checked : box12112_25_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram570_run (by decide +kernel)

def box12112_25_gram568 : Tree 12 := .split 0 0x0 2 3 (82831660741693) box12112_25_gram569 box12112_25_gram570
private theorem box12112_25_gram568_checked : box12112_25_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram568_run box12112_25_gram568_left_eq box12112_25_gram568_right_eq box12112_25_gram569_checked box12112_25_gram570_checked

def box12112_25_gram564 : Tree 12 := .split 6 0x726393629062865265326032 2 8 (-106521794291262) box12112_25_gram565 box12112_25_gram568
private theorem box12112_25_gram564_checked : box12112_25_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram556_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram564_run box12112_25_gram564_left_eq box12112_25_gram564_right_eq box12112_25_gram565_checked box12112_25_gram568_checked

def box12112_25_gram556 : Tree 12 := .split 4 0x9271728372302130 3 6 (7877775931097) box12112_25_gram557 box12112_25_gram564
private theorem box12112_25_gram556_checked : box12112_25_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram556_run box12112_25_gram556_left_eq box12112_25_gram556_right_eq box12112_25_gram557_checked box12112_25_gram564_checked

def box12112_25_gram542 : Tree 12 := .split 0 0x0 2 3 (74874992685891) box12112_25_gram543 box12112_25_gram556
private theorem box12112_25_gram542_checked : box12112_25_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram542_run box12112_25_gram542_left_eq box12112_25_gram542_right_eq box12112_25_gram543_checked box12112_25_gram556_checked

private def box12112_25_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram541_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_25_gram571_run0 : Option (Grid 12) := box12112_25_gram571_run0Rows.map Grid.ofRows
private theorem box12112_25_gram571_run0_eq : (box12112_25_gram541_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram571_run0 := by decide +kernel

private theorem box12112_25_gram571_run : box12112_25_gram541_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram571_run0 :=
  box12112_25_gram571_run0_eq

private def box12112_25_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram571_run0 0 0 2 3 (74874992685891) false).map Grid.toRows)
private def box12112_25_gram571_left : Option (Grid 12) := box12112_25_gram571_leftRows.map Grid.ofRows
private theorem box12112_25_gram571_left_eq : splitChild? row12112Orientation.signs box12112_25_gram571_run0 0 0 2 3 (74874992685891) false = box12112_25_gram571_left := by decide +kernel

private def box12112_25_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram571_run0 0 0 2 3 (74874992685891) true).map Grid.toRows)
private def box12112_25_gram571_right : Option (Grid 12) := box12112_25_gram571_rightRows.map Grid.ofRows
private theorem box12112_25_gram571_right_eq : splitChild? row12112Orientation.signs box12112_25_gram571_run0 0 0 2 3 (74874992685891) true = box12112_25_gram571_right := by decide +kernel

private def box12112_25_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram571_left.bind (run row12112Orientation.signs 32 0x86418431432164304310421043b260824031b263806343b24251b3875496b873b863b26365325132b38795865386b873b863b37265325386b2638163b37286327283b263726386526532813261322130))).map Grid.toRows)
private def box12112_25_gram572_run0 : Option (Grid 12) := box12112_25_gram572_run0Rows.map Grid.ofRows
private theorem box12112_25_gram572_run0_eq : (box12112_25_gram571_left.bind (run row12112Orientation.signs 32 0x86418431432164304310421043b260824031b263806343b24251b3875496b873b863b26365325132b38795865386b873b863b37265325386b2638163b37286327283b263726386526532813261322130)) = box12112_25_gram572_run0 := by decide +kernel

private def box12112_25_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram572_run0.bind (run row12112Orientation.signs 8 0x86418431432164304310421043b26082))).map Grid.toRows)
private def box12112_25_gram572_run32 : Option (Grid 12) := box12112_25_gram572_run32Rows.map Grid.ofRows
private theorem box12112_25_gram572_run32_eq : (box12112_25_gram572_run0.bind (run row12112Orientation.signs 8 0x86418431432164304310421043b26082)) = box12112_25_gram572_run32 := by decide +kernel

private theorem box12112_25_gram572_run : box12112_25_gram571_left.bind (run row12112Orientation.signs 40 0x86418431432164304310421043b260824031b263806343b24251b3875496b873b863b26365325132b38795865386b873b863b37265325386b2638163b37286327283b263726386526532813261322130) = box12112_25_gram572_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x86418431432164304310421043b260824031b263806343b24251b3875496b873b863b26365325132b38795865386b873b863b37265325386b2638163b37286327283b263726386526532813261322130 box12112_25_gram572_run0_eq (box12112_25_gram572_run32_eq)

def box12112_25_gram572 : Tree 12 := .close 40 0x86418431432164304310421043b260824031b263806343b24251b3875496b873b863b26365325132b38795865386b873b863b37265325386b2638163b37286327283b263726386526532813261322130
private theorem box12112_25_gram572_checked : box12112_25_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram571_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram572_run (by decide +kernel)

private def box12112_25_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram571_right.bind (run row12112Orientation.signs 11 0x867376327283726376838652653242105382b1622130))).map Grid.toRows)
private def box12112_25_gram573_run0 : Option (Grid 12) := box12112_25_gram573_run0Rows.map Grid.ofRows
private theorem box12112_25_gram573_run0_eq : (box12112_25_gram571_right.bind (run row12112Orientation.signs 11 0x867376327283726376838652653242105382b1622130)) = box12112_25_gram573_run0 := by decide +kernel

private theorem box12112_25_gram573_run : box12112_25_gram571_right.bind (run row12112Orientation.signs 11 0x867376327283726376838652653242105382b1622130) = box12112_25_gram573_run0 :=
  box12112_25_gram573_run0_eq

private def box12112_25_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram573_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram573_left : Option (Grid 12) := box12112_25_gram573_leftRows.map Grid.ofRows
private theorem box12112_25_gram573_left_eq : splitChild? row12112Orientation.signs box12112_25_gram573_run0 0 0 3 6 (7877775931097) false = box12112_25_gram573_left := by decide +kernel

private def box12112_25_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram573_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram573_right : Option (Grid 12) := box12112_25_gram573_rightRows.map Grid.ofRows
private theorem box12112_25_gram573_right_eq : splitChild? row12112Orientation.signs box12112_25_gram573_run0 0 0 3 6 (7877775931097) true = box12112_25_gram573_right := by decide +kernel

private def box12112_25_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram573_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_25_gram574_run0 : Option (Grid 12) := box12112_25_gram574_run0Rows.map Grid.ofRows
private theorem box12112_25_gram574_run0_eq : (box12112_25_gram573_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_25_gram574_run0 := by decide +kernel

private theorem box12112_25_gram574_run : box12112_25_gram573_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_25_gram574_run0 :=
  box12112_25_gram574_run0_eq

private def box12112_25_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram574_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram574_left : Option (Grid 12) := box12112_25_gram574_leftRows.map Grid.ofRows
private theorem box12112_25_gram574_left_eq : splitChild? row12112Orientation.signs box12112_25_gram574_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram574_left := by decide +kernel

private def box12112_25_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram574_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram574_right : Option (Grid 12) := box12112_25_gram574_rightRows.map Grid.ofRows
private theorem box12112_25_gram574_right_eq : splitChild? row12112Orientation.signs box12112_25_gram574_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram574_right := by decide +kernel

private theorem box12112_25_gram575_run : box12112_25_gram574_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram574_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram574_left

private def box12112_25_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram574_left 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram575_left : Option (Grid 12) := box12112_25_gram575_leftRows.map Grid.ofRows
private theorem box12112_25_gram575_left_eq : splitChild? row12112Orientation.signs box12112_25_gram574_left 0 0 2 3 (82831660741693) false = box12112_25_gram575_left := by decide +kernel

private def box12112_25_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram574_left 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram575_right : Option (Grid 12) := box12112_25_gram575_rightRows.map Grid.ofRows
private theorem box12112_25_gram575_right_eq : splitChild? row12112Orientation.signs box12112_25_gram574_left 0 0 2 3 (82831660741693) true = box12112_25_gram575_right := by decide +kernel

private def box12112_25_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram575_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130))).map Grid.toRows)
private def box12112_25_gram576_run0 : Option (Grid 12) := box12112_25_gram576_run0Rows.map Grid.ofRows
private theorem box12112_25_gram576_run0_eq : (box12112_25_gram575_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130)) = box12112_25_gram576_run0 := by decide +kernel

private theorem box12112_25_gram576_run : box12112_25_gram575_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130) = box12112_25_gram576_run0 :=
  box12112_25_gram576_run0_eq

def box12112_25_gram576 : Tree 12 := .close 14 0x91848453438184615461658253829182518286328132613251322130
private theorem box12112_25_gram576_checked : box12112_25_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram576_run (by decide +kernel)

private def box12112_25_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram575_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_25_gram577_run0 : Option (Grid 12) := box12112_25_gram577_run0Rows.map Grid.ofRows
private theorem box12112_25_gram577_run0_eq : (box12112_25_gram575_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_25_gram577_run0 := by decide +kernel

private theorem box12112_25_gram577_run : box12112_25_gram575_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_25_gram577_run0 :=
  box12112_25_gram577_run0_eq

def box12112_25_gram577 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_25_gram577_checked : box12112_25_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram577_run (by decide +kernel)

def box12112_25_gram575 : Tree 12 := .split 0 0x0 2 3 (82831660741693) box12112_25_gram576 box12112_25_gram577
private theorem box12112_25_gram575_checked : box12112_25_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram574_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram575_run box12112_25_gram575_left_eq box12112_25_gram575_right_eq box12112_25_gram576_checked box12112_25_gram577_checked

private def box12112_25_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_25_gram578_run0 : Option (Grid 12) := box12112_25_gram578_run0Rows.map Grid.ofRows
private theorem box12112_25_gram578_run0_eq : (box12112_25_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_25_gram578_run0 := by decide +kernel

private theorem box12112_25_gram578_run : box12112_25_gram574_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_25_gram578_run0 :=
  box12112_25_gram578_run0_eq

def box12112_25_gram578 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_25_gram578_checked : box12112_25_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram578_run (by decide +kernel)

def box12112_25_gram574 : Tree 12 := .split 1 0x6132 2 8 (-83839848594067) box12112_25_gram575 box12112_25_gram578
private theorem box12112_25_gram574_checked : box12112_25_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram573_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram574_run box12112_25_gram574_left_eq box12112_25_gram574_right_eq box12112_25_gram575_checked box12112_25_gram578_checked

private def box12112_25_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram573_right.bind (run row12112Orientation.signs 2 0x86326032))).map Grid.toRows)
private def box12112_25_gram579_run0 : Option (Grid 12) := box12112_25_gram579_run0Rows.map Grid.ofRows
private theorem box12112_25_gram579_run0_eq : (box12112_25_gram573_right.bind (run row12112Orientation.signs 2 0x86326032)) = box12112_25_gram579_run0 := by decide +kernel

private theorem box12112_25_gram579_run : box12112_25_gram573_right.bind (run row12112Orientation.signs 2 0x86326032) = box12112_25_gram579_run0 :=
  box12112_25_gram579_run0_eq

private def box12112_25_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram579_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram579_left : Option (Grid 12) := box12112_25_gram579_leftRows.map Grid.ofRows
private theorem box12112_25_gram579_left_eq : splitChild? row12112Orientation.signs box12112_25_gram579_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram579_left := by decide +kernel

private def box12112_25_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram579_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram579_right : Option (Grid 12) := box12112_25_gram579_rightRows.map Grid.ofRows
private theorem box12112_25_gram579_right_eq : splitChild? row12112Orientation.signs box12112_25_gram579_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram579_right := by decide +kernel

private def box12112_25_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram579_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582))).map Grid.toRows)
private def box12112_25_gram580_run0 : Option (Grid 12) := box12112_25_gram580_run0Rows.map Grid.ofRows
private theorem box12112_25_gram580_run0_eq : (box12112_25_gram579_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582)) = box12112_25_gram580_run0 := by decide +kernel

private theorem box12112_25_gram580_run : box12112_25_gram579_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582) = box12112_25_gram580_run0 :=
  box12112_25_gram580_run0_eq

private def box12112_25_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram580_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram580_left : Option (Grid 12) := box12112_25_gram580_leftRows.map Grid.ofRows
private theorem box12112_25_gram580_left_eq : splitChild? row12112Orientation.signs box12112_25_gram580_run0 0 0 2 3 (82831660741693) false = box12112_25_gram580_left := by decide +kernel

private def box12112_25_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram580_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram580_right : Option (Grid 12) := box12112_25_gram580_rightRows.map Grid.ofRows
private theorem box12112_25_gram580_right_eq : splitChild? row12112Orientation.signs box12112_25_gram580_run0 0 0 2 3 (82831660741693) true = box12112_25_gram580_right := by decide +kernel

private def box12112_25_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram580_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130))).map Grid.toRows)
private def box12112_25_gram581_run0 : Option (Grid 12) := box12112_25_gram581_run0Rows.map Grid.ofRows
private theorem box12112_25_gram581_run0_eq : (box12112_25_gram580_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130)) = box12112_25_gram581_run0 := by decide +kernel

private theorem box12112_25_gram581_run : box12112_25_gram580_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130) = box12112_25_gram581_run0 :=
  box12112_25_gram581_run0_eq

def box12112_25_gram581 : Tree 12 := .close 18 0x21b7b1a5a19472837183b563b2636582538291825182b37286326532b132813251322130
private theorem box12112_25_gram581_checked : box12112_25_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram581_run (by decide +kernel)

private def box12112_25_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram580_right.bind (run row12112Orientation.signs 12 0x918484534381846154615382918251828132613251322130))).map Grid.toRows)
private def box12112_25_gram582_run0 : Option (Grid 12) := box12112_25_gram582_run0Rows.map Grid.ofRows
private theorem box12112_25_gram582_run0_eq : (box12112_25_gram580_right.bind (run row12112Orientation.signs 12 0x918484534381846154615382918251828132613251322130)) = box12112_25_gram582_run0 := by decide +kernel

private theorem box12112_25_gram582_run : box12112_25_gram580_right.bind (run row12112Orientation.signs 12 0x918484534381846154615382918251828132613251322130) = box12112_25_gram582_run0 :=
  box12112_25_gram582_run0_eq

def box12112_25_gram582 : Tree 12 := .close 12 0x918484534381846154615382918251828132613251322130
private theorem box12112_25_gram582_checked : box12112_25_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram582_run (by decide +kernel)

def box12112_25_gram580 : Tree 12 := .split 9 0xb263b372b263b372b263b3727283b2636582 2 3 (82831660741693) box12112_25_gram581 box12112_25_gram582
private theorem box12112_25_gram580_checked : box12112_25_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram580_run box12112_25_gram580_left_eq box12112_25_gram580_right_eq box12112_25_gram581_checked box12112_25_gram582_checked

private def box12112_25_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram579_right.bind (run row12112Orientation.signs 16 0x8094806390826082906240818421928642858465816380636582618286328132))).map Grid.toRows)
private def box12112_25_gram583_run0 : Option (Grid 12) := box12112_25_gram583_run0Rows.map Grid.ofRows
private theorem box12112_25_gram583_run0_eq : (box12112_25_gram579_right.bind (run row12112Orientation.signs 16 0x8094806390826082906240818421928642858465816380636582618286328132)) = box12112_25_gram583_run0 := by decide +kernel

private theorem box12112_25_gram583_run : box12112_25_gram579_right.bind (run row12112Orientation.signs 16 0x8094806390826082906240818421928642858465816380636582618286328132) = box12112_25_gram583_run0 :=
  box12112_25_gram583_run0_eq

def box12112_25_gram583 : Tree 12 := .close 16 0x8094806390826082906240818421928642858465816380636582618286328132
private theorem box12112_25_gram583_checked : box12112_25_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram583_run (by decide +kernel)

def box12112_25_gram579 : Tree 12 := .split 2 0x86326032 2 8 (-83839848594067) box12112_25_gram580 box12112_25_gram583
private theorem box12112_25_gram579_checked : box12112_25_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram573_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram579_run box12112_25_gram579_left_eq box12112_25_gram579_right_eq box12112_25_gram580_checked box12112_25_gram583_checked

def box12112_25_gram573 : Tree 12 := .split 11 0x867376327283726376838652653242105382b1622130 3 6 (7877775931097) box12112_25_gram574 box12112_25_gram579
private theorem box12112_25_gram573_checked : box12112_25_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram573_run box12112_25_gram573_left_eq box12112_25_gram573_right_eq box12112_25_gram574_checked box12112_25_gram579_checked

def box12112_25_gram571 : Tree 12 := .split 1 0x4285 2 3 (74874992685891) box12112_25_gram572 box12112_25_gram573
private theorem box12112_25_gram571_checked : box12112_25_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram571_run box12112_25_gram571_left_eq box12112_25_gram571_right_eq box12112_25_gram572_checked box12112_25_gram573_checked

def box12112_25_gram541 : Tree 12 := .split 2 0x51205063 2 8 (-95180821442664) box12112_25_gram542 box12112_25_gram571
theorem box12112_25_gram541_checked : box12112_25_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram541_run box12112_25_gram541_left_eq box12112_25_gram541_right_eq box12112_25_gram542_checked box12112_25_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
