module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram539_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_16_gram551_run0 : Option (Grid 12) := box12112_16_gram551_run0Rows.map Grid.ofRows
private theorem box12112_16_gram551_run0_eq : (box12112_16_gram539_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_16_gram551_run0 := by decide +kernel

private theorem box12112_16_gram551_run : box12112_16_gram539_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_16_gram551_run0 :=
  box12112_16_gram551_run0_eq

private def box12112_16_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram551_run0 0 0 2 3 (49987141502239) false).map Grid.toRows)
private def box12112_16_gram551_left : Option (Grid 12) := box12112_16_gram551_leftRows.map Grid.ofRows
private theorem box12112_16_gram551_left_eq : splitChild? row12112Orientation.signs box12112_16_gram551_run0 0 0 2 3 (49987141502239) false = box12112_16_gram551_left := by decide +kernel

private def box12112_16_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram551_run0 0 0 2 3 (49987141502239) true).map Grid.toRows)
private def box12112_16_gram551_right : Option (Grid 12) := box12112_16_gram551_rightRows.map Grid.ofRows
private theorem box12112_16_gram551_right_eq : splitChild? row12112Orientation.signs box12112_16_gram551_run0 0 0 2 3 (49987141502239) true = box12112_16_gram551_right := by decide +kernel

private def box12112_16_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram551_left.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130))).map Grid.toRows)
private def box12112_16_gram552_run0 : Option (Grid 12) := box12112_16_gram552_run0Rows.map Grid.ofRows
private theorem box12112_16_gram552_run0_eq : (box12112_16_gram551_left.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130)) = box12112_16_gram552_run0 := by decide +kernel

private theorem box12112_16_gram552_run : box12112_16_gram551_left.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130) = box12112_16_gram552_run0 :=
  box12112_16_gram552_run0_eq

private def box12112_16_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram552_run0 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram552_left : Option (Grid 12) := box12112_16_gram552_leftRows.map Grid.ofRows
private theorem box12112_16_gram552_left_eq : splitChild? row12112Orientation.signs box12112_16_gram552_run0 0 0 3 6 (87553456830974) false = box12112_16_gram552_left := by decide +kernel

private def box12112_16_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram552_run0 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram552_right : Option (Grid 12) := box12112_16_gram552_rightRows.map Grid.ofRows
private theorem box12112_16_gram552_right_eq : splitChild? row12112Orientation.signs box12112_16_gram552_run0 0 0 3 6 (87553456830974) true = box12112_16_gram552_right := by decide +kernel

private def box12112_16_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram552_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b173b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_16_gram553_run0 : Option (Grid 12) := box12112_16_gram553_run0Rows.map Grid.ofRows
private theorem box12112_16_gram553_run0_eq : (box12112_16_gram552_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b173b263b37272857563b2637263768365326132)) = box12112_16_gram553_run0 := by decide +kernel

private theorem box12112_16_gram553_run : box12112_16_gram552_left.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b173b263b37272857563b2637263768365326132) = box12112_16_gram553_run0 :=
  box12112_16_gram553_run0_eq

private def box12112_16_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram553_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram553_left : Option (Grid 12) := box12112_16_gram553_leftRows.map Grid.ofRows
private theorem box12112_16_gram553_left_eq : splitChild? row12112Orientation.signs box12112_16_gram553_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram553_left := by decide +kernel

private def box12112_16_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram553_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram553_right : Option (Grid 12) := box12112_16_gram553_rightRows.map Grid.ofRows
private theorem box12112_16_gram553_right_eq : splitChild? row12112Orientation.signs box12112_16_gram553_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram553_right := by decide +kernel

private def box12112_16_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram553_left.bind (run row12112Orientation.signs 32 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b8b873b563b263516351b2b372b362b132b263b372b362b563b263b372b362a28572857283))).map Grid.toRows)
private def box12112_16_gram554_run0 : Option (Grid 12) := box12112_16_gram554_run0Rows.map Grid.ofRows
private theorem box12112_16_gram554_run0_eq : (box12112_16_gram553_left.bind (run row12112Orientation.signs 32 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b8b873b563b263516351b2b372b362b132b263b372b362b563b263b372b362a28572857283)) = box12112_16_gram554_run0 := by decide +kernel

private def box12112_16_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram554_run0.bind (run row12112Orientation.signs 29 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b362))).map Grid.toRows)
private def box12112_16_gram554_run32 : Option (Grid 12) := box12112_16_gram554_run32Rows.map Grid.ofRows
private theorem box12112_16_gram554_run32_eq : (box12112_16_gram554_run0.bind (run row12112Orientation.signs 29 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b362)) = box12112_16_gram554_run32 := by decide +kernel

private theorem box12112_16_gram554_run : box12112_16_gram553_left.bind (run row12112Orientation.signs 61 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b8b873b563b263516351b2b372b362b132b263b372b362b563b263b372b362a28572857283) = box12112_16_gram554_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b8b873b563b263516351b2b372b362b132b263b372b362b563b263b372b362a28572857283 box12112_16_gram554_run0_eq (box12112_16_gram554_run32_eq)

private def box12112_16_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram554_run32 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram554_left : Option (Grid 12) := box12112_16_gram554_leftRows.map Grid.ofRows
private theorem box12112_16_gram554_left_eq : splitChild? row12112Orientation.signs box12112_16_gram554_run32 0 0 2 3 (36109087950165) false = box12112_16_gram554_left := by decide +kernel

private def box12112_16_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram554_run32 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram554_right : Option (Grid 12) := box12112_16_gram554_rightRows.map Grid.ofRows
private theorem box12112_16_gram554_right_eq : splitChild? row12112Orientation.signs box12112_16_gram554_run32 0 0 2 3 (36109087950165) true = box12112_16_gram554_right := by decide +kernel

private def box12112_16_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram554_left.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36272b37283b263b362))).map Grid.toRows)
private def box12112_16_gram555_run0 : Option (Grid 12) := box12112_16_gram555_run0Rows.map Grid.ofRows
private theorem box12112_16_gram555_run0_eq : (box12112_16_gram554_left.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36272b37283b263b362)) = box12112_16_gram555_run0 := by decide +kernel

private theorem box12112_16_gram555_run : box12112_16_gram554_left.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36272b37283b263b362) = box12112_16_gram555_run0 :=
  box12112_16_gram555_run0_eq

def box12112_16_gram555 : Tree 12 := .close 9 0xb283b873b263b372b36272b37283b263b362
private theorem box12112_16_gram555_checked : box12112_16_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram554_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram555_run (by decide +kernel)

private def box12112_16_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram554_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b36275b872857283b873b563b263b372b362653251322130))).map Grid.toRows)
private def box12112_16_gram556_run0 : Option (Grid 12) := box12112_16_gram556_run0Rows.map Grid.ofRows
private theorem box12112_16_gram556_run0_eq : (box12112_16_gram554_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b36275b872857283b873b563b263b372b362653251322130)) = box12112_16_gram556_run0 := by decide +kernel

private def box12112_16_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram556_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_16_gram556_run32 : Option (Grid 12) := box12112_16_gram556_run32Rows.map Grid.ofRows
private theorem box12112_16_gram556_run32_eq : (box12112_16_gram556_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_16_gram556_run32 := by decide +kernel

private theorem box12112_16_gram556_run : box12112_16_gram554_right.bind (run row12112Orientation.signs 36 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b36275b872857283b873b563b263b372b362653251322130) = box12112_16_gram556_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b36275b872857283b873b563b263b372b362653251322130 box12112_16_gram556_run0_eq (box12112_16_gram556_run32_eq)

def box12112_16_gram556 : Tree 12 := .close 36 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172b362a152b532b1327132a2b8a8b5728572b3b873b563b263b372b36275b872857283b873b563b263b372b362653251322130
private theorem box12112_16_gram556_checked : box12112_16_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram554_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram556_run (by decide +kernel)

def box12112_16_gram554 : Tree 12 := .split 61 0x75b87285b873b563b263b372b36275b87285b873b563b263b37275b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b8b873b563b263516351b2b372b362b132b263b372b362b563b263b372b362a28572857283 2 3 (36109087950165) box12112_16_gram555 box12112_16_gram556
private theorem box12112_16_gram554_checked : box12112_16_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram553_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram554_run box12112_16_gram554_left_eq box12112_16_gram554_right_eq box12112_16_gram555_checked box12112_16_gram556_checked

private def box12112_16_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram553_right.bind (run row12112Orientation.signs 2 0x83b7b832))).map Grid.toRows)
private def box12112_16_gram557_run0 : Option (Grid 12) := box12112_16_gram557_run0Rows.map Grid.ofRows
private theorem box12112_16_gram557_run0_eq : (box12112_16_gram553_right.bind (run row12112Orientation.signs 2 0x83b7b832)) = box12112_16_gram557_run0 := by decide +kernel

private theorem box12112_16_gram557_run : box12112_16_gram553_right.bind (run row12112Orientation.signs 2 0x83b7b832) = box12112_16_gram557_run0 :=
  box12112_16_gram557_run0_eq

def box12112_16_gram557 : Tree 12 := .close 2 0x83b7b832
private theorem box12112_16_gram557_checked : box12112_16_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram553_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram557_run (by decide +kernel)

def box12112_16_gram553 : Tree 12 := .split 15 0xb263b372b362b263b372b173b263b37272857563b2637263768365326132 2 8 (-137666693116436) box12112_16_gram554 box12112_16_gram557
private theorem box12112_16_gram553_checked : box12112_16_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram552_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram553_run box12112_16_gram553_left_eq box12112_16_gram553_right_eq box12112_16_gram554_checked box12112_16_gram557_checked

private def box12112_16_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram552_right.bind (run row12112Orientation.signs 23 0x32b6b273b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_16_gram558_run0 : Option (Grid 12) := box12112_16_gram558_run0Rows.map Grid.ofRows
private theorem box12112_16_gram558_run0_eq : (box12112_16_gram552_right.bind (run row12112Orientation.signs 23 0x32b6b273b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_16_gram558_run0 := by decide +kernel

private theorem box12112_16_gram558_run : box12112_16_gram552_right.bind (run row12112Orientation.signs 23 0x32b6b273b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_16_gram558_run0 :=
  box12112_16_gram558_run0_eq

def box12112_16_gram558 : Tree 12 := .close 23 0x32b6b273b372b36232b6728582b372b3b873b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_16_gram558_checked : box12112_16_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram558_run (by decide +kernel)

def box12112_16_gram552 : Tree 12 := .split 24 0xb387b873b263b362b387b873b263b362b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130 3 6 (87553456830974) box12112_16_gram553 box12112_16_gram558
private theorem box12112_16_gram552_checked : box12112_16_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram552_run box12112_16_gram552_left_eq box12112_16_gram552_right_eq box12112_16_gram553_checked box12112_16_gram558_checked

private def box12112_16_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram551_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_16_gram559_run0 : Option (Grid 12) := box12112_16_gram559_run0Rows.map Grid.ofRows
private theorem box12112_16_gram559_run0_eq : (box12112_16_gram551_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_16_gram559_run0 := by decide +kernel

private theorem box12112_16_gram559_run : box12112_16_gram551_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_16_gram559_run0 :=
  box12112_16_gram559_run0_eq

private def box12112_16_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram559_run0 0 0 3 6 (87553456830974) false).map Grid.toRows)
private def box12112_16_gram559_left : Option (Grid 12) := box12112_16_gram559_leftRows.map Grid.ofRows
private theorem box12112_16_gram559_left_eq : splitChild? row12112Orientation.signs box12112_16_gram559_run0 0 0 3 6 (87553456830974) false = box12112_16_gram559_left := by decide +kernel

private def box12112_16_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram559_run0 0 0 3 6 (87553456830974) true).map Grid.toRows)
private def box12112_16_gram559_right : Option (Grid 12) := box12112_16_gram559_rightRows.map Grid.ofRows
private theorem box12112_16_gram559_right_eq : splitChild? row12112Orientation.signs box12112_16_gram559_run0 0 0 3 6 (87553456830974) true = box12112_16_gram559_right := by decide +kernel

private def box12112_16_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram559_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032))).map Grid.toRows)
private def box12112_16_gram560_run0 : Option (Grid 12) := box12112_16_gram560_run0Rows.map Grid.ofRows
private theorem box12112_16_gram560_run0_eq : (box12112_16_gram559_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032)) = box12112_16_gram560_run0 := by decide +kernel

private theorem box12112_16_gram560_run : box12112_16_gram559_left.bind (run row12112Orientation.signs 6 0x513251207683506365326032) = box12112_16_gram560_run0 :=
  box12112_16_gram560_run0_eq

private def box12112_16_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram560_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram560_left : Option (Grid 12) := box12112_16_gram560_leftRows.map Grid.ofRows
private theorem box12112_16_gram560_left_eq : splitChild? row12112Orientation.signs box12112_16_gram560_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram560_left := by decide +kernel

private def box12112_16_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram560_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram560_right : Option (Grid 12) := box12112_16_gram560_rightRows.map Grid.ofRows
private theorem box12112_16_gram560_right_eq : splitChild? row12112Orientation.signs box12112_16_gram560_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram560_right := by decide +kernel

private def box12112_16_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram560_left.bind (run row12112Orientation.signs 18 0x7285b263b37291727521b1207285b263b063b37275217285b263752172857521a2857283))).map Grid.toRows)
private def box12112_16_gram561_run0 : Option (Grid 12) := box12112_16_gram561_run0Rows.map Grid.ofRows
private theorem box12112_16_gram561_run0_eq : (box12112_16_gram560_left.bind (run row12112Orientation.signs 18 0x7285b263b37291727521b1207285b263b063b37275217285b263752172857521a2857283)) = box12112_16_gram561_run0 := by decide +kernel

private theorem box12112_16_gram561_run : box12112_16_gram560_left.bind (run row12112Orientation.signs 18 0x7285b263b37291727521b1207285b263b063b37275217285b263752172857521a2857283) = box12112_16_gram561_run0 :=
  box12112_16_gram561_run0_eq

private def box12112_16_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram561_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram561_left : Option (Grid 12) := box12112_16_gram561_leftRows.map Grid.ofRows
private theorem box12112_16_gram561_left_eq : splitChild? row12112Orientation.signs box12112_16_gram561_run0 0 0 2 3 (63865195054313) false = box12112_16_gram561_left := by decide +kernel

private def box12112_16_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram561_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram561_right : Option (Grid 12) := box12112_16_gram561_rightRows.map Grid.ofRows
private theorem box12112_16_gram561_right_eq : splitChild? row12112Orientation.signs box12112_16_gram561_run0 0 0 2 3 (63865195054313) true = box12112_16_gram561_right := by decide +kernel

private def box12112_16_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram561_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a5a194b563b263b372b1729172b3627285b263b3727521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_16_gram562_run0 : Option (Grid 12) := box12112_16_gram562_run0Rows.map Grid.ofRows
private theorem box12112_16_gram562_run0_eq : (box12112_16_gram561_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a5a194b563b263b372b1729172b3627285b263b3727521728572837183b263b372815275326532813251322130)) = box12112_16_gram562_run0 := by decide +kernel

private def box12112_16_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram562_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a25151bab1a5a194))).map Grid.toRows)
private def box12112_16_gram562_run32 : Option (Grid 12) := box12112_16_gram562_run32Rows.map Grid.ofRows
private theorem box12112_16_gram562_run32_eq : (box12112_16_gram562_run0.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a25151bab1a5a194)) = box12112_16_gram562_run32 := by decide +kernel

private theorem box12112_16_gram562_run : box12112_16_gram561_left.bind (run row12112Orientation.signs 39 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a5a194b563b263b372b1729172b3627285b263b3727521728572837183b263b372815275326532813251322130) = box12112_16_gram562_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a5a194b563b263b372b1729172b3627285b263b3727521728572837183b263b372815275326532813251322130 box12112_16_gram562_run0_eq (box12112_16_gram562_run32_eq)

def box12112_16_gram562 : Tree 12 := .close 39 0xb1a2a152a2b1a25151bab1a5a194b563b263b3729172a152b1327132a2b1b321b1a5a194b563b263b372b1729172b3627285b263b3727521728572837183b263b372815275326532813251322130
private theorem box12112_16_gram562_checked : box12112_16_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram562_run (by decide +kernel)

private def box12112_16_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram561_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132a251a941a321a3b7a2b7a3877285a194b2635382b372a1729172a2518231a72175217285a194728391837183b263b37293628152753281326132513292712130))).map Grid.toRows)
private def box12112_16_gram563_run0 : Option (Grid 12) := box12112_16_gram563_run0Rows.map Grid.ofRows
private theorem box12112_16_gram563_run0_eq : (box12112_16_gram561_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132a251a941a321a3b7a2b7a3877285a194b2635382b372a1729172a2518231a72175217285a194728391837183b263b37293628152753281326132513292712130)) = box12112_16_gram563_run0 := by decide +kernel

private def box12112_16_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram563_run0.bind (run row12112Orientation.signs 15 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132))).map Grid.toRows)
private def box12112_16_gram563_run32 : Option (Grid 12) := box12112_16_gram563_run32Rows.map Grid.ofRows
private theorem box12112_16_gram563_run32_eq : (box12112_16_gram563_run0.bind (run row12112Orientation.signs 15 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132)) = box12112_16_gram563_run32 := by decide +kernel

private theorem box12112_16_gram563_run : box12112_16_gram561_right.bind (run row12112Orientation.signs 47 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132a251a941a321a3b7a2b7a3877285a194b2635382b372a1729172a2518231a72175217285a194728391837183b263b37293628152753281326132513292712130) = box12112_16_gram563_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132a251a941a321a3b7a2b7a3877285a194b2635382b372a1729172a2518231a72175217285a194728391837183b263b37293628152753281326132513292712130 box12112_16_gram563_run0_eq (box12112_16_gram563_run32_eq)

def box12112_16_gram563 : Tree 12 := .close 47 0x21baa1b6b1a5a194b563b263a653a253b372b1729172a152a63265325132a251a941a321a3b7a2b7a3877285a194b2635382b372a1729172a2518231a72175217285a194728391837183b263b37293628152753281326132513292712130
private theorem box12112_16_gram563_checked : box12112_16_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram563_run (by decide +kernel)

def box12112_16_gram561 : Tree 12 := .split 18 0x7285b263b37291727521b1207285b263b063b37275217285b263752172857521a2857283 2 3 (63865195054313) box12112_16_gram562 box12112_16_gram563
private theorem box12112_16_gram561_checked : box12112_16_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram561_run box12112_16_gram561_left_eq box12112_16_gram561_right_eq box12112_16_gram562_checked box12112_16_gram563_checked

private theorem box12112_16_gram564_run : box12112_16_gram560_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram560_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram560_right

private def box12112_16_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram560_right 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram564_left : Option (Grid 12) := box12112_16_gram564_leftRows.map Grid.ofRows
private theorem box12112_16_gram564_left_eq : splitChild? row12112Orientation.signs box12112_16_gram560_right 0 0 2 3 (63865195054313) false = box12112_16_gram564_left := by decide +kernel

private def box12112_16_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram560_right 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram564_right : Option (Grid 12) := box12112_16_gram564_rightRows.map Grid.ofRows
private theorem box12112_16_gram564_right_eq : splitChild? row12112Orientation.signs box12112_16_gram560_right 0 0 2 3 (63865195054313) true = box12112_16_gram564_right := by decide +kernel

private def box12112_16_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram564_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b3727285b1657563b263726381526532613251322130))).map Grid.toRows)
private def box12112_16_gram565_run0 : Option (Grid 12) := box12112_16_gram565_run0Rows.map Grid.ofRows
private theorem box12112_16_gram565_run0_eq : (box12112_16_gram564_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b3727285b1657563b263726381526532613251322130)) = box12112_16_gram565_run0 := by decide +kernel

private theorem box12112_16_gram565_run : box12112_16_gram564_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b3727285b1657563b263726381526532613251322130) = box12112_16_gram565_run0 :=
  box12112_16_gram565_run0_eq

private def box12112_16_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram565_run0 0 0 3 6 (75615993679327) false).map Grid.toRows)
private def box12112_16_gram565_left : Option (Grid 12) := box12112_16_gram565_leftRows.map Grid.ofRows
private theorem box12112_16_gram565_left_eq : splitChild? row12112Orientation.signs box12112_16_gram565_run0 0 0 3 6 (75615993679327) false = box12112_16_gram565_left := by decide +kernel

private def box12112_16_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram565_run0 0 0 3 6 (75615993679327) true).map Grid.toRows)
private def box12112_16_gram565_right : Option (Grid 12) := box12112_16_gram565_rightRows.map Grid.ofRows
private theorem box12112_16_gram565_right_eq : splitChild? row12112Orientation.signs box12112_16_gram565_run0 0 0 3 6 (75615993679327) true = box12112_16_gram565_right := by decide +kernel

private def box12112_16_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram565_left.bind (run row12112Orientation.signs 24 0xb1a2a152b132a2b1a25151bab263b372a152b132a2b1b321b1a57285a194b5637563b2637263b37291626532b1326132))).map Grid.toRows)
private def box12112_16_gram566_run0 : Option (Grid 12) := box12112_16_gram566_run0Rows.map Grid.ofRows
private theorem box12112_16_gram566_run0_eq : (box12112_16_gram565_left.bind (run row12112Orientation.signs 24 0xb1a2a152b132a2b1a25151bab263b372a152b132a2b1b321b1a57285a194b5637563b2637263b37291626532b1326132)) = box12112_16_gram566_run0 := by decide +kernel

private theorem box12112_16_gram566_run : box12112_16_gram565_left.bind (run row12112Orientation.signs 24 0xb1a2a152b132a2b1a25151bab263b372a152b132a2b1b321b1a57285a194b5637563b2637263b37291626532b1326132) = box12112_16_gram566_run0 :=
  box12112_16_gram566_run0_eq

def box12112_16_gram566 : Tree 12 := .close 24 0xb1a2a152b132a2b1a25151bab263b372a152b132a2b1b321b1a57285a194b5637563b2637263b37291626532b1326132
private theorem box12112_16_gram566_checked : box12112_16_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram566_run (by decide +kernel)

private def box12112_16_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram565_right.bind (run row12112Orientation.signs 28 0xb1a5a194b583b18391835183b8738173b56371b2b37293629271b321b1a57285a194b5637563b26372638163b372b36291626532b1326132))).map Grid.toRows)
private def box12112_16_gram567_run0 : Option (Grid 12) := box12112_16_gram567_run0Rows.map Grid.ofRows
private theorem box12112_16_gram567_run0_eq : (box12112_16_gram565_right.bind (run row12112Orientation.signs 28 0xb1a5a194b583b18391835183b8738173b56371b2b37293629271b321b1a57285a194b5637563b26372638163b372b36291626532b1326132)) = box12112_16_gram567_run0 := by decide +kernel

private theorem box12112_16_gram567_run : box12112_16_gram565_right.bind (run row12112Orientation.signs 28 0xb1a5a194b583b18391835183b8738173b56371b2b37293629271b321b1a57285a194b5637563b26372638163b372b36291626532b1326132) = box12112_16_gram567_run0 :=
  box12112_16_gram567_run0_eq

def box12112_16_gram567 : Tree 12 := .close 28 0xb1a5a194b583b18391835183b8738173b56371b2b37293629271b321b1a57285a194b5637563b26372638163b372b36291626532b1326132
private theorem box12112_16_gram567_checked : box12112_16_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram567_run (by decide +kernel)

def box12112_16_gram565 : Tree 12 := .split 17 0xb263b372b263b3729271b263b3727285b1657563b263726381526532613251322130 3 6 (75615993679327) box12112_16_gram566 box12112_16_gram567
private theorem box12112_16_gram565_checked : box12112_16_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram565_run box12112_16_gram565_left_eq box12112_16_gram565_right_eq box12112_16_gram566_checked box12112_16_gram567_checked

private def box12112_16_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram564_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372728592717521b1607285728371837563b263b06381528132613251322130))).map Grid.toRows)
private def box12112_16_gram568_run0 : Option (Grid 12) := box12112_16_gram568_run0Rows.map Grid.ofRows
private theorem box12112_16_gram568_run0_eq : (box12112_16_gram564_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372728592717521b1607285728371837563b263b06381528132613251322130)) = box12112_16_gram568_run0 := by decide +kernel

private theorem box12112_16_gram568_run : box12112_16_gram564_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372728592717521b1607285728371837563b263b06381528132613251322130) = box12112_16_gram568_run0 :=
  box12112_16_gram568_run0_eq

private def box12112_16_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram568_run0 0 0 3 6 (75615993679327) false).map Grid.toRows)
private def box12112_16_gram568_left : Option (Grid 12) := box12112_16_gram568_leftRows.map Grid.ofRows
private theorem box12112_16_gram568_left_eq : splitChild? row12112Orientation.signs box12112_16_gram568_run0 0 0 3 6 (75615993679327) false = box12112_16_gram568_left := by decide +kernel

private def box12112_16_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram568_run0 0 0 3 6 (75615993679327) true).map Grid.toRows)
private def box12112_16_gram568_right : Option (Grid 12) := box12112_16_gram568_rightRows.map Grid.ofRows
private theorem box12112_16_gram568_right_eq : splitChild? row12112Orientation.signs box12112_16_gram568_run0 0 0 3 6 (75615993679327) true = box12112_16_gram568_right := by decide +kernel

private def box12112_16_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram568_left.bind (run row12112Orientation.signs 25 0x51a4a1b2b172a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_16_gram569_run0 : Option (Grid 12) := box12112_16_gram569_run0Rows.map Grid.ofRows
private theorem box12112_16_gram569_run0_eq : (box12112_16_gram568_left.bind (run row12112Orientation.signs 25 0x51a4a1b2b172a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132)) = box12112_16_gram569_run0 := by decide +kernel

private theorem box12112_16_gram569_run : box12112_16_gram568_left.bind (run row12112Orientation.signs 25 0x51a4a1b2b172a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132) = box12112_16_gram569_run0 :=
  box12112_16_gram569_run0_eq

def box12112_16_gram569 : Tree 12 := .close 25 0x51a4a1b2b172a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132
private theorem box12112_16_gram569_checked : box12112_16_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram568_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram569_run (by decide +kernel)

private def box12112_16_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram568_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b2637263b372b172a152a2b1b321b1a57285a1947683b5637563b263b172b362916265326132))).map Grid.toRows)
private def box12112_16_gram570_run0 : Option (Grid 12) := box12112_16_gram570_run0Rows.map Grid.ofRows
private theorem box12112_16_gram570_run0_eq : (box12112_16_gram568_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b2637263b372b172a152a2b1b321b1a57285a1947683b5637563b263b172b362916265326132)) = box12112_16_gram570_run0 := by decide +kernel

private theorem box12112_16_gram570_run : box12112_16_gram568_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b2637263b372b172a152a2b1b321b1a57285a1947683b5637563b263b172b362916265326132) = box12112_16_gram570_run0 :=
  box12112_16_gram570_run0_eq

def box12112_16_gram570 : Tree 12 := .close 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b2637263b372b172a152a2b1b321b1a57285a1947683b5637563b263b172b362916265326132
private theorem box12112_16_gram570_checked : box12112_16_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram570_run (by decide +kernel)

def box12112_16_gram568 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372728592717521b1607285728371837563b263b06381528132613251322130 3 6 (75615993679327) box12112_16_gram569 box12112_16_gram570
private theorem box12112_16_gram568_checked : box12112_16_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram568_run box12112_16_gram568_left_eq box12112_16_gram568_right_eq box12112_16_gram569_checked box12112_16_gram570_checked

def box12112_16_gram564 : Tree 12 := .split 0 0x0 2 3 (63865195054313) box12112_16_gram565 box12112_16_gram568
private theorem box12112_16_gram564_checked : box12112_16_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram564_run box12112_16_gram564_left_eq box12112_16_gram564_right_eq box12112_16_gram565_checked box12112_16_gram568_checked

def box12112_16_gram560 : Tree 12 := .split 6 0x513251207683506365326032 2 8 (-137666693116436) box12112_16_gram561 box12112_16_gram564
private theorem box12112_16_gram560_checked : box12112_16_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram559_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram560_run box12112_16_gram560_left_eq box12112_16_gram560_right_eq box12112_16_gram561_checked box12112_16_gram564_checked

private def box12112_16_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram559_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_16_gram571_run0 : Option (Grid 12) := box12112_16_gram571_run0Rows.map Grid.ofRows
private theorem box12112_16_gram571_run0_eq : (box12112_16_gram559_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_16_gram571_run0 := by decide +kernel

private theorem box12112_16_gram571_run : box12112_16_gram559_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_16_gram571_run0 :=
  box12112_16_gram571_run0_eq

private def box12112_16_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram571_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram571_left : Option (Grid 12) := box12112_16_gram571_leftRows.map Grid.ofRows
private theorem box12112_16_gram571_left_eq : splitChild? row12112Orientation.signs box12112_16_gram571_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram571_left := by decide +kernel

private def box12112_16_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram571_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram571_right : Option (Grid 12) := box12112_16_gram571_rightRows.map Grid.ofRows
private theorem box12112_16_gram571_right_eq : splitChild? row12112Orientation.signs box12112_16_gram571_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram571_right := by decide +kernel

private def box12112_16_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram571_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b263b372b263b372b362b263b372a28572857283b263))).map Grid.toRows)
private def box12112_16_gram572_run0 : Option (Grid 12) := box12112_16_gram572_run0Rows.map Grid.ofRows
private theorem box12112_16_gram572_run0_eq : (box12112_16_gram571_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b263b372b263b372b362b263b372a28572857283b263)) = box12112_16_gram572_run0 := by decide +kernel

private theorem box12112_16_gram572_run : box12112_16_gram571_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b263b372b263b372b362b263b372a28572857283b263) = box12112_16_gram572_run0 :=
  box12112_16_gram572_run0_eq

private def box12112_16_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram572_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram572_left : Option (Grid 12) := box12112_16_gram572_leftRows.map Grid.ofRows
private theorem box12112_16_gram572_left_eq : splitChild? row12112Orientation.signs box12112_16_gram572_run0 0 0 2 3 (63865195054313) false = box12112_16_gram572_left := by decide +kernel

private def box12112_16_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram572_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram572_right : Option (Grid 12) := box12112_16_gram572_rightRows.map Grid.ofRows
private theorem box12112_16_gram572_right_eq : splitChild? row12112Orientation.signs box12112_16_gram572_run0 0 0 2 3 (63865195054313) true = box12112_16_gram572_right := by decide +kernel

private def box12112_16_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram572_left.bind (run row12112Orientation.signs 30 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b563b263b372b3627532653251322130))).map Grid.toRows)
private def box12112_16_gram573_run0 : Option (Grid 12) := box12112_16_gram573_run0Rows.map Grid.ofRows
private theorem box12112_16_gram573_run0_eq : (box12112_16_gram572_left.bind (run row12112Orientation.signs 30 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b563b263b372b3627532653251322130)) = box12112_16_gram573_run0 := by decide +kernel

private theorem box12112_16_gram573_run : box12112_16_gram572_left.bind (run row12112Orientation.signs 30 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b563b263b372b3627532653251322130) = box12112_16_gram573_run0 :=
  box12112_16_gram573_run0_eq

def box12112_16_gram573 : Tree 12 := .close 30 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b563b372b1729172b362a1527132a2b8a8b5728572b3b873b563b263b372b3627532653251322130
private theorem box12112_16_gram573_checked : box12112_16_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram573_run (by decide +kernel)

private def box12112_16_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram572_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7a387b1a57285b563b26353825182b372b172a1729172b36265328132a2518231a72175217285a19472837183b263538291628152753281326132513292712130))).map Grid.toRows)
private def box12112_16_gram574_run0 : Option (Grid 12) := box12112_16_gram574_run0Rows.map Grid.ofRows
private theorem box12112_16_gram574_run0_eq : (box12112_16_gram572_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7a387b1a57285b563b26353825182b372b172a1729172b36265328132a2518231a72175217285a19472837183b263538291628152753281326132513292712130)) = box12112_16_gram574_run0 := by decide +kernel

private def box12112_16_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram574_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7))).map Grid.toRows)
private def box12112_16_gram574_run32 : Option (Grid 12) := box12112_16_gram574_run32Rows.map Grid.ofRows
private theorem box12112_16_gram574_run32_eq : (box12112_16_gram574_run0.bind (run row12112Orientation.signs 15 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7)) = box12112_16_gram574_run32 := by decide +kernel

private theorem box12112_16_gram574_run : box12112_16_gram572_right.bind (run row12112Orientation.signs 47 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7a387b1a57285b563b26353825182b372b172a1729172b36265328132a2518231a72175217285a19472837183b263538291628152753281326132513292712130) = box12112_16_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7a387b1a57285b563b26353825182b372b172a1729172b36265328132a2518231a72175217285a19472837183b263538291628152753281326132513292712130 box12112_16_gram574_run0_eq (box12112_16_gram574_run32_eq)

def box12112_16_gram574 : Tree 12 := .close 47 0xb1a5a194b5a3b563b372b1729172b362a3526532a941a32151baa3b7a2b7a387b1a57285b563b26353825182b372b172a1729172b36265328132a2518231a72175217285a19472837183b263538291628152753281326132513292712130
private theorem box12112_16_gram574_checked : box12112_16_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram574_run (by decide +kernel)

def box12112_16_gram572 : Tree 12 := .split 18 0xb263b372b263b372b362b263b372b263b372b263b372b362b263b372a28572857283b263 2 3 (63865195054313) box12112_16_gram573 box12112_16_gram574
private theorem box12112_16_gram572_checked : box12112_16_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram572_run box12112_16_gram572_left_eq box12112_16_gram572_right_eq box12112_16_gram573_checked box12112_16_gram574_checked

private def box12112_16_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram571_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_16_gram575_run0 : Option (Grid 12) := box12112_16_gram575_run0Rows.map Grid.ofRows
private theorem box12112_16_gram575_run0_eq : (box12112_16_gram571_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b362b263b3727285b263)) = box12112_16_gram575_run0 := by decide +kernel

private theorem box12112_16_gram575_run : box12112_16_gram571_right.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b263b372b362b263b3727285b263) = box12112_16_gram575_run0 :=
  box12112_16_gram575_run0_eq

private def box12112_16_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram575_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram575_left : Option (Grid 12) := box12112_16_gram575_leftRows.map Grid.ofRows
private theorem box12112_16_gram575_left_eq : splitChild? row12112Orientation.signs box12112_16_gram575_run0 0 0 2 3 (63865195054313) false = box12112_16_gram575_left := by decide +kernel

private def box12112_16_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram575_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram575_right : Option (Grid 12) := box12112_16_gram575_rightRows.map Grid.ofRows
private theorem box12112_16_gram575_right_eq : splitChild? row12112Orientation.signs box12112_16_gram575_run0 0 0 2 3 (63865195054313) true = box12112_16_gram575_right := by decide +kernel

private def box12112_16_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram575_left.bind (run row12112Orientation.signs 22 0x21b7b1a57285a19482b3b583b873b563b263b3729172b3627132728572b37563b263b372b362653251322130))).map Grid.toRows)
private def box12112_16_gram576_run0 : Option (Grid 12) := box12112_16_gram576_run0Rows.map Grid.ofRows
private theorem box12112_16_gram576_run0_eq : (box12112_16_gram575_left.bind (run row12112Orientation.signs 22 0x21b7b1a57285a19482b3b583b873b563b263b3729172b3627132728572b37563b263b372b362653251322130)) = box12112_16_gram576_run0 := by decide +kernel

private theorem box12112_16_gram576_run : box12112_16_gram575_left.bind (run row12112Orientation.signs 22 0x21b7b1a57285a19482b3b583b873b563b263b3729172b3627132728572b37563b263b372b362653251322130) = box12112_16_gram576_run0 :=
  box12112_16_gram576_run0_eq

def box12112_16_gram576 : Tree 12 := .close 22 0x21b7b1a57285a19482b3b583b873b563b263b3729172b3627132728572b37563b263b372b362653251322130
private theorem box12112_16_gram576_checked : box12112_16_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram576_run (by decide +kernel)

private def box12112_16_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram575_right.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263b372b362a152a2b1a7217521b1a5728572b3b563b263b372b172b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130))).map Grid.toRows)
private def box12112_16_gram577_run0 : Option (Grid 12) := box12112_16_gram577_run0Rows.map Grid.ofRows
private theorem box12112_16_gram577_run0_eq : (box12112_16_gram575_right.bind (run row12112Orientation.signs 32 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263b372b362a152a2b1a7217521b1a5728572b3b563b263b372b172b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130)) = box12112_16_gram577_run0 := by decide +kernel

private def box12112_16_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram577_run0.bind (run row12112Orientation.signs 12 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263))).map Grid.toRows)
private def box12112_16_gram577_run32 : Option (Grid 12) := box12112_16_gram577_run32Rows.map Grid.ofRows
private theorem box12112_16_gram577_run32_eq : (box12112_16_gram577_run0.bind (run row12112Orientation.signs 12 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263)) = box12112_16_gram577_run32 := by decide +kernel

private theorem box12112_16_gram577_run : box12112_16_gram575_right.bind (run row12112Orientation.signs 44 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263b372b362a152a2b1a7217521b1a5728572b3b563b263b372b172b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130) = box12112_16_gram577_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263b372b362a152a2b1a7217521b1a5728572b3b563b263b372b172b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130 box12112_16_gram577_run0_eq (box12112_16_gram577_run32_eq)

def box12112_16_gram577 : Tree 12 := .close 44 0x32b6b285b5a3b563b372a321a3b8a3b7728572b3b873b263b372b362a152a2b1a7217521b1a5728572b3b563b263b372b172b362a25175217285a19471837563b26372638163b372b3629162815265326132513292712130
private theorem box12112_16_gram577_checked : box12112_16_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram577_run (by decide +kernel)

def box12112_16_gram575 : Tree 12 := .split 12 0xb263b372b362b263b372b263b372b362b263b3727285b263 2 3 (63865195054313) box12112_16_gram576 box12112_16_gram577
private theorem box12112_16_gram575_checked : box12112_16_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram575_run box12112_16_gram575_left_eq box12112_16_gram575_right_eq box12112_16_gram576_checked box12112_16_gram577_checked

def box12112_16_gram571 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-137666693116436) box12112_16_gram572 box12112_16_gram575
private theorem box12112_16_gram571_checked : box12112_16_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram559_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram571_run box12112_16_gram571_left_eq box12112_16_gram571_right_eq box12112_16_gram572_checked box12112_16_gram575_checked

def box12112_16_gram559 : Tree 12 := .split 1 0x2130 3 6 (87553456830974) box12112_16_gram560 box12112_16_gram571
private theorem box12112_16_gram559_checked : box12112_16_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram551_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram559_run box12112_16_gram559_left_eq box12112_16_gram559_right_eq box12112_16_gram560_checked box12112_16_gram571_checked

def box12112_16_gram551 : Tree 12 := .split 1 0x6582 2 3 (49987141502239) box12112_16_gram552 box12112_16_gram559
theorem box12112_16_gram551_checked : box12112_16_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram539_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram551_run box12112_16_gram551_left_eq box12112_16_gram551_right_eq box12112_16_gram552_checked box12112_16_gram559_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
