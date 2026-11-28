module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram513_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_28_gram514_run0 : Option (Grid 12) := box12112_28_gram514_run0Rows.map Grid.ofRows
private theorem box12112_28_gram514_run0_eq : (box12112_28_gram513_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_28_gram514_run0 := by decide +kernel

private theorem box12112_28_gram514_run : box12112_28_gram513_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_28_gram514_run0 :=
  box12112_28_gram514_run0_eq

private def box12112_28_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram514_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram514_left : Option (Grid 12) := box12112_28_gram514_leftRows.map Grid.ofRows
private theorem box12112_28_gram514_left_eq : splitChild? row12112Orientation.signs box12112_28_gram514_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram514_left := by decide +kernel

private def box12112_28_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram514_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram514_right : Option (Grid 12) := box12112_28_gram514_rightRows.map Grid.ofRows
private theorem box12112_28_gram514_right_eq : splitChild? row12112Orientation.signs box12112_28_gram514_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram514_right := by decide +kernel

private theorem box12112_28_gram515_run : box12112_28_gram514_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram514_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram514_left

private def box12112_28_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram514_left 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram515_left : Option (Grid 12) := box12112_28_gram515_leftRows.map Grid.ofRows
private theorem box12112_28_gram515_left_eq : splitChild? row12112Orientation.signs box12112_28_gram514_left 0 0 2 3 (76210373282339) false = box12112_28_gram515_left := by decide +kernel

private def box12112_28_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram514_left 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram515_right : Option (Grid 12) := box12112_28_gram515_rightRows.map Grid.ofRows
private theorem box12112_28_gram515_right_eq : splitChild? row12112Orientation.signs box12112_28_gram514_left 0 0 2 3 (76210373282339) true = box12112_28_gram515_right := by decide +kernel

private def box12112_28_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram515_left.bind (run row12112Orientation.signs 3 0x516261322130))).map Grid.toRows)
private def box12112_28_gram516_run0 : Option (Grid 12) := box12112_28_gram516_run0Rows.map Grid.ofRows
private theorem box12112_28_gram516_run0_eq : (box12112_28_gram515_left.bind (run row12112Orientation.signs 3 0x516261322130)) = box12112_28_gram516_run0 := by decide +kernel

private theorem box12112_28_gram516_run : box12112_28_gram515_left.bind (run row12112Orientation.signs 3 0x516261322130) = box12112_28_gram516_run0 :=
  box12112_28_gram516_run0_eq

private def box12112_28_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram516_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram516_left : Option (Grid 12) := box12112_28_gram516_leftRows.map Grid.ofRows
private theorem box12112_28_gram516_left_eq : splitChild? row12112Orientation.signs box12112_28_gram516_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram516_left := by decide +kernel

private def box12112_28_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram516_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram516_right : Option (Grid 12) := box12112_28_gram516_rightRows.map Grid.ofRows
private theorem box12112_28_gram516_right_eq : splitChild? row12112Orientation.signs box12112_28_gram516_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram516_right := by decide +kernel

private def box12112_28_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram516_left.bind (run row12112Orientation.signs 6 0x867376327283726361326032))).map Grid.toRows)
private def box12112_28_gram517_run0 : Option (Grid 12) := box12112_28_gram517_run0Rows.map Grid.ofRows
private theorem box12112_28_gram517_run0_eq : (box12112_28_gram516_left.bind (run row12112Orientation.signs 6 0x867376327283726361326032)) = box12112_28_gram517_run0 := by decide +kernel

private theorem box12112_28_gram517_run : box12112_28_gram516_left.bind (run row12112Orientation.signs 6 0x867376327283726361326032) = box12112_28_gram517_run0 :=
  box12112_28_gram517_run0_eq

private def box12112_28_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram517_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram517_left : Option (Grid 12) := box12112_28_gram517_leftRows.map Grid.ofRows
private theorem box12112_28_gram517_left_eq : splitChild? row12112Orientation.signs box12112_28_gram517_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram517_left := by decide +kernel

private def box12112_28_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram517_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram517_right : Option (Grid 12) := box12112_28_gram517_rightRows.map Grid.ofRows
private theorem box12112_28_gram517_right_eq : splitChild? row12112Orientation.signs box12112_28_gram517_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram517_right := by decide +kernel

private def box12112_28_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram517_left.bind (run row12112Orientation.signs 9 0x918281327132927192867283816380638632))).map Grid.toRows)
private def box12112_28_gram518_run0 : Option (Grid 12) := box12112_28_gram518_run0Rows.map Grid.ofRows
private theorem box12112_28_gram518_run0_eq : (box12112_28_gram517_left.bind (run row12112Orientation.signs 9 0x918281327132927192867283816380638632)) = box12112_28_gram518_run0 := by decide +kernel

private theorem box12112_28_gram518_run : box12112_28_gram517_left.bind (run row12112Orientation.signs 9 0x918281327132927192867283816380638632) = box12112_28_gram518_run0 :=
  box12112_28_gram518_run0_eq

private def box12112_28_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram518_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram518_left : Option (Grid 12) := box12112_28_gram518_leftRows.map Grid.ofRows
private theorem box12112_28_gram518_left_eq : splitChild? row12112Orientation.signs box12112_28_gram518_run0 0 0 2 3 (68305038111734) false = box12112_28_gram518_left := by decide +kernel

private def box12112_28_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram518_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram518_right : Option (Grid 12) := box12112_28_gram518_rightRows.map Grid.ofRows
private theorem box12112_28_gram518_right_eq : splitChild? row12112Orientation.signs box12112_28_gram518_run0 0 0 2 3 (68305038111734) true = box12112_28_gram518_right := by decide +kernel

private def box12112_28_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram518_left.bind (run row12112Orientation.signs 13 0x6194648164808491918691839362863281326132803292712130))).map Grid.toRows)
private def box12112_28_gram519_run0 : Option (Grid 12) := box12112_28_gram519_run0Rows.map Grid.ofRows
private theorem box12112_28_gram519_run0_eq : (box12112_28_gram518_left.bind (run row12112Orientation.signs 13 0x6194648164808491918691839362863281326132803292712130)) = box12112_28_gram519_run0 := by decide +kernel

private theorem box12112_28_gram519_run : box12112_28_gram518_left.bind (run row12112Orientation.signs 13 0x6194648164808491918691839362863281326132803292712130) = box12112_28_gram519_run0 :=
  box12112_28_gram519_run0_eq

def box12112_28_gram519 : Tree 12 := .close 13 0x6194648164808491918691839362863281326132803292712130
private theorem box12112_28_gram519_checked : box12112_28_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram519_run (by decide +kernel)

private def box12112_28_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram518_right.bind (run row12112Orientation.signs 10 0x3261619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_28_gram520_run0 : Option (Grid 12) := box12112_28_gram520_run0Rows.map Grid.ofRows
private theorem box12112_28_gram520_run0_eq : (box12112_28_gram518_right.bind (run row12112Orientation.signs 10 0x3261619881969183936286328132613292712130)) = box12112_28_gram520_run0 := by decide +kernel

private theorem box12112_28_gram520_run : box12112_28_gram518_right.bind (run row12112Orientation.signs 10 0x3261619881969183936286328132613292712130) = box12112_28_gram520_run0 :=
  box12112_28_gram520_run0_eq

def box12112_28_gram520 : Tree 12 := .close 10 0x3261619881969183936286328132613292712130
private theorem box12112_28_gram520_checked : box12112_28_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram520_run (by decide +kernel)

def box12112_28_gram518 : Tree 12 := .split 9 0x918281327132927192867283816380638632 2 3 (68305038111734) box12112_28_gram519 box12112_28_gram520
private theorem box12112_28_gram518_checked : box12112_28_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram518_run box12112_28_gram518_left_eq box12112_28_gram518_right_eq box12112_28_gram519_checked box12112_28_gram520_checked

private def box12112_28_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram517_right.bind (run row12112Orientation.signs 9 0xb263b376b16576837283b563658253828632))).map Grid.toRows)
private def box12112_28_gram521_run0 : Option (Grid 12) := box12112_28_gram521_run0Rows.map Grid.ofRows
private theorem box12112_28_gram521_run0_eq : (box12112_28_gram517_right.bind (run row12112Orientation.signs 9 0xb263b376b16576837283b563658253828632)) = box12112_28_gram521_run0 := by decide +kernel

private theorem box12112_28_gram521_run : box12112_28_gram517_right.bind (run row12112Orientation.signs 9 0xb263b376b16576837283b563658253828632) = box12112_28_gram521_run0 :=
  box12112_28_gram521_run0_eq

private def box12112_28_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram521_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram521_left : Option (Grid 12) := box12112_28_gram521_leftRows.map Grid.ofRows
private theorem box12112_28_gram521_left_eq : splitChild? row12112Orientation.signs box12112_28_gram521_run0 0 0 2 3 (68305038111734) false = box12112_28_gram521_left := by decide +kernel

private def box12112_28_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram521_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram521_right : Option (Grid 12) := box12112_28_gram521_rightRows.map Grid.ofRows
private theorem box12112_28_gram521_right_eq : splitChild? row12112Orientation.signs box12112_28_gram521_run0 0 0 2 3 (68305038111734) true = box12112_28_gram521_right := by decide +kernel

private def box12112_28_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram521_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_28_gram522_run0 : Option (Grid 12) := box12112_28_gram522_run0Rows.map Grid.ofRows
private theorem box12112_28_gram522_run0_eq : (box12112_28_gram521_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_28_gram522_run0 := by decide +kernel

private theorem box12112_28_gram522_run : box12112_28_gram521_left.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_28_gram522_run0 :=
  box12112_28_gram522_run0_eq

def box12112_28_gram522 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_28_gram522_checked : box12112_28_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram522_run (by decide +kernel)

private def box12112_28_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram521_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130))).map Grid.toRows)
private def box12112_28_gram523_run0 : Option (Grid 12) := box12112_28_gram523_run0Rows.map Grid.ofRows
private theorem box12112_28_gram523_run0_eq : (box12112_28_gram521_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130)) = box12112_28_gram523_run0 := by decide +kernel

private theorem box12112_28_gram523_run : box12112_28_gram521_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130) = box12112_28_gram523_run0 :=
  box12112_28_gram523_run0_eq

def box12112_28_gram523 : Tree 12 := .close 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a1947283b263538291825182b37286328132713251322130
private theorem box12112_28_gram523_checked : box12112_28_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram523_run (by decide +kernel)

def box12112_28_gram521 : Tree 12 := .split 9 0xb263b376b16576837283b563658253828632 2 3 (68305038111734) box12112_28_gram522 box12112_28_gram523
private theorem box12112_28_gram521_checked : box12112_28_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram521_run box12112_28_gram521_left_eq box12112_28_gram521_right_eq box12112_28_gram522_checked box12112_28_gram523_checked

def box12112_28_gram517 : Tree 12 := .split 6 0x867376327283726361326032 2 8 (-107688636678230) box12112_28_gram518 box12112_28_gram521
private theorem box12112_28_gram517_checked : box12112_28_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram517_run box12112_28_gram517_left_eq box12112_28_gram517_right_eq box12112_28_gram518_checked box12112_28_gram521_checked

private def box12112_28_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram516_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_28_gram524_run0 : Option (Grid 12) := box12112_28_gram524_run0Rows.map Grid.ofRows
private theorem box12112_28_gram524_run0_eq : (box12112_28_gram516_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_28_gram524_run0 := by decide +kernel

private theorem box12112_28_gram524_run : box12112_28_gram516_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_28_gram524_run0 :=
  box12112_28_gram524_run0_eq

private def box12112_28_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram524_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram524_left : Option (Grid 12) := box12112_28_gram524_leftRows.map Grid.ofRows
private theorem box12112_28_gram524_left_eq : splitChild? row12112Orientation.signs box12112_28_gram524_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram524_left := by decide +kernel

private def box12112_28_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram524_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram524_right : Option (Grid 12) := box12112_28_gram524_rightRows.map Grid.ofRows
private theorem box12112_28_gram524_right_eq : splitChild? row12112Orientation.signs box12112_28_gram524_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram524_right := by decide +kernel

private def box12112_28_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram524_left.bind (run row12112Orientation.signs 6 0x865265327683728353828632))).map Grid.toRows)
private def box12112_28_gram525_run0 : Option (Grid 12) := box12112_28_gram525_run0Rows.map Grid.ofRows
private theorem box12112_28_gram525_run0_eq : (box12112_28_gram524_left.bind (run row12112Orientation.signs 6 0x865265327683728353828632)) = box12112_28_gram525_run0 := by decide +kernel

private theorem box12112_28_gram525_run : box12112_28_gram524_left.bind (run row12112Orientation.signs 6 0x865265327683728353828632) = box12112_28_gram525_run0 :=
  box12112_28_gram525_run0_eq

private def box12112_28_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram525_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram525_left : Option (Grid 12) := box12112_28_gram525_leftRows.map Grid.ofRows
private theorem box12112_28_gram525_left_eq : splitChild? row12112Orientation.signs box12112_28_gram525_run0 0 0 2 3 (68305038111734) false = box12112_28_gram525_left := by decide +kernel

private def box12112_28_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram525_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram525_right : Option (Grid 12) := box12112_28_gram525_rightRows.map Grid.ofRows
private theorem box12112_28_gram525_right_eq : splitChild? row12112Orientation.signs box12112_28_gram525_run0 0 0 2 3 (68305038111734) true = box12112_28_gram525_right := by decide +kernel

private def box12112_28_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram525_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276b16576837283658253828632813261322130))).map Grid.toRows)
private def box12112_28_gram526_run0 : Option (Grid 12) := box12112_28_gram526_run0Rows.map Grid.ofRows
private theorem box12112_28_gram526_run0_eq : (box12112_28_gram525_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276b16576837283658253828632813261322130)) = box12112_28_gram526_run0 := by decide +kernel

private theorem box12112_28_gram526_run : box12112_28_gram525_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276b16576837283658253828632813261322130) = box12112_28_gram526_run0 :=
  box12112_28_gram526_run0_eq

def box12112_28_gram526 : Tree 12 := .close 23 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276b16576837283658253828632813261322130
private theorem box12112_28_gram526_checked : box12112_28_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram526_run (by decide +kernel)

private def box12112_28_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram525_right.bind (run row12112Orientation.signs 32 0x8410819640969086408661946483849143919071869081969086918370639362906281328032927190719286768372839183718381638063706393629062863281326132603292712130))).map Grid.toRows)
private def box12112_28_gram527_run0 : Option (Grid 12) := box12112_28_gram527_run0Rows.map Grid.ofRows
private theorem box12112_28_gram527_run0_eq : (box12112_28_gram525_right.bind (run row12112Orientation.signs 32 0x8410819640969086408661946483849143919071869081969086918370639362906281328032927190719286768372839183718381638063706393629062863281326132603292712130)) = box12112_28_gram527_run0 := by decide +kernel

private def box12112_28_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram527_run0.bind (run row12112Orientation.signs 5 0x84108196409690864086))).map Grid.toRows)
private def box12112_28_gram527_run32 : Option (Grid 12) := box12112_28_gram527_run32Rows.map Grid.ofRows
private theorem box12112_28_gram527_run32_eq : (box12112_28_gram527_run0.bind (run row12112Orientation.signs 5 0x84108196409690864086)) = box12112_28_gram527_run32 := by decide +kernel

private theorem box12112_28_gram527_run : box12112_28_gram525_right.bind (run row12112Orientation.signs 37 0x8410819640969086408661946483849143919071869081969086918370639362906281328032927190719286768372839183718381638063706393629062863281326132603292712130) = box12112_28_gram527_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8410819640969086408661946483849143919071869081969086918370639362906281328032927190719286768372839183718381638063706393629062863281326132603292712130 box12112_28_gram527_run0_eq (box12112_28_gram527_run32_eq)

def box12112_28_gram527 : Tree 12 := .close 37 0x8410819640969086408661946483849143919071869081969086918370639362906281328032927190719286768372839183718381638063706393629062863281326132603292712130
private theorem box12112_28_gram527_checked : box12112_28_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram527_run (by decide +kernel)

def box12112_28_gram525 : Tree 12 := .split 6 0x865265327683728353828632 2 3 (68305038111734) box12112_28_gram526 box12112_28_gram527
private theorem box12112_28_gram525_checked : box12112_28_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram525_run box12112_28_gram525_left_eq box12112_28_gram525_right_eq box12112_28_gram526_checked box12112_28_gram527_checked

private def box12112_28_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram524_right.bind (run row12112Orientation.signs 8 0xb276b165768386325132728353828652))).map Grid.toRows)
private def box12112_28_gram528_run0 : Option (Grid 12) := box12112_28_gram528_run0Rows.map Grid.ofRows
private theorem box12112_28_gram528_run0_eq : (box12112_28_gram524_right.bind (run row12112Orientation.signs 8 0xb276b165768386325132728353828652)) = box12112_28_gram528_run0 := by decide +kernel

private theorem box12112_28_gram528_run : box12112_28_gram524_right.bind (run row12112Orientation.signs 8 0xb276b165768386325132728353828652) = box12112_28_gram528_run0 :=
  box12112_28_gram528_run0_eq

private def box12112_28_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram528_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram528_left : Option (Grid 12) := box12112_28_gram528_leftRows.map Grid.ofRows
private theorem box12112_28_gram528_left_eq : splitChild? row12112Orientation.signs box12112_28_gram528_run0 0 0 2 3 (68305038111734) false = box12112_28_gram528_left := by decide +kernel

private def box12112_28_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram528_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram528_right : Option (Grid 12) := box12112_28_gram528_rightRows.map Grid.ofRows
private theorem box12112_28_gram528_right_eq : splitChild? row12112Orientation.signs box12112_28_gram528_run0 0 0 2 3 (68305038111734) true = box12112_28_gram528_right := by decide +kernel

private def box12112_28_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram528_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132))).map Grid.toRows)
private def box12112_28_gram529_run0 : Option (Grid 12) := box12112_28_gram529_run0Rows.map Grid.ofRows
private theorem box12112_28_gram529_run0_eq : (box12112_28_gram528_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132)) = box12112_28_gram529_run0 := by decide +kernel

private theorem box12112_28_gram529_run : box12112_28_gram528_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132) = box12112_28_gram529_run0 :=
  box12112_28_gram529_run0_eq

def box12112_28_gram529 : Tree 12 := .close 11 0x61949184648384534381846153829182863281326132
private theorem box12112_28_gram529_checked : box12112_28_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram529_run (by decide +kernel)

private def box12112_28_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram528_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b17265329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_28_gram530_run0 : Option (Grid 12) := box12112_28_gram530_run0Rows.map Grid.ofRows
private theorem box12112_28_gram530_run0_eq : (box12112_28_gram528_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b17265329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_28_gram530_run0 := by decide +kernel

private theorem box12112_28_gram530_run : box12112_28_gram528_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9829182b372b17265329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_28_gram530_run0 :=
  box12112_28_gram530_run0_eq

def box12112_28_gram530 : Tree 12 := .close 23 0xb1a5a194b563a9829182b372b17265329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_28_gram530_checked : box12112_28_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram530_run (by decide +kernel)

def box12112_28_gram528 : Tree 12 := .split 8 0xb276b165768386325132728353828652 2 3 (68305038111734) box12112_28_gram529 box12112_28_gram530
private theorem box12112_28_gram528_checked : box12112_28_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram528_run box12112_28_gram528_left_eq box12112_28_gram528_right_eq box12112_28_gram529_checked box12112_28_gram530_checked

def box12112_28_gram524 : Tree 12 := .split 1 0x6532 2 8 (-107688636678230) box12112_28_gram525 box12112_28_gram528
private theorem box12112_28_gram524_checked : box12112_28_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram524_run box12112_28_gram524_left_eq box12112_28_gram524_right_eq box12112_28_gram525_checked box12112_28_gram528_checked

def box12112_28_gram516 : Tree 12 := .split 3 0x516261322130 3 6 (-14329785043531) box12112_28_gram517 box12112_28_gram524
private theorem box12112_28_gram516_checked : box12112_28_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram516_run box12112_28_gram516_left_eq box12112_28_gram516_right_eq box12112_28_gram517_checked box12112_28_gram524_checked

private def box12112_28_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram515_right.bind (run row12112Orientation.signs 11 0x92719183936292715120728350638632813260322130))).map Grid.toRows)
private def box12112_28_gram531_run0 : Option (Grid 12) := box12112_28_gram531_run0Rows.map Grid.ofRows
private theorem box12112_28_gram531_run0_eq : (box12112_28_gram515_right.bind (run row12112Orientation.signs 11 0x92719183936292715120728350638632813260322130)) = box12112_28_gram531_run0 := by decide +kernel

private theorem box12112_28_gram531_run : box12112_28_gram515_right.bind (run row12112Orientation.signs 11 0x92719183936292715120728350638632813260322130) = box12112_28_gram531_run0 :=
  box12112_28_gram531_run0_eq

private def box12112_28_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram531_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram531_left : Option (Grid 12) := box12112_28_gram531_leftRows.map Grid.ofRows
private theorem box12112_28_gram531_left_eq : splitChild? row12112Orientation.signs box12112_28_gram531_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram531_left := by decide +kernel

private def box12112_28_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram531_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram531_right : Option (Grid 12) := box12112_28_gram531_rightRows.map Grid.ofRows
private theorem box12112_28_gram531_right_eq : splitChild? row12112Orientation.signs box12112_28_gram531_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram531_right := by decide +kernel

private def box12112_28_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram531_left.bind (run row12112Orientation.signs 4 0x9271918386739362))).map Grid.toRows)
private def box12112_28_gram532_run0 : Option (Grid 12) := box12112_28_gram532_run0Rows.map Grid.ofRows
private theorem box12112_28_gram532_run0_eq : (box12112_28_gram531_left.bind (run row12112Orientation.signs 4 0x9271918386739362)) = box12112_28_gram532_run0 := by decide +kernel

private theorem box12112_28_gram532_run : box12112_28_gram531_left.bind (run row12112Orientation.signs 4 0x9271918386739362) = box12112_28_gram532_run0 :=
  box12112_28_gram532_run0_eq

private def box12112_28_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram532_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram532_left : Option (Grid 12) := box12112_28_gram532_leftRows.map Grid.ofRows
private theorem box12112_28_gram532_left_eq : splitChild? row12112Orientation.signs box12112_28_gram532_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram532_left := by decide +kernel

private def box12112_28_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram532_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram532_right : Option (Grid 12) := box12112_28_gram532_rightRows.map Grid.ofRows
private theorem box12112_28_gram532_right_eq : splitChild? row12112Orientation.signs box12112_28_gram532_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram532_right := by decide +kernel

private def box12112_28_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram532_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_28_gram533_run0 : Option (Grid 12) := box12112_28_gram533_run0Rows.map Grid.ofRows
private theorem box12112_28_gram533_run0_eq : (box12112_28_gram532_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132)) = box12112_28_gram533_run0 := by decide +kernel

private theorem box12112_28_gram533_run : box12112_28_gram532_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132) = box12112_28_gram533_run0 :=
  box12112_28_gram533_run0_eq

def box12112_28_gram533 : Tree 12 := .close 9 0x869286329271829692867283918386328132
private theorem box12112_28_gram533_checked : box12112_28_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram533_run (by decide +kernel)

private theorem box12112_28_gram534_run : box12112_28_gram532_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram532_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram532_right

private def box12112_28_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram532_right 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram534_left : Option (Grid 12) := box12112_28_gram534_leftRows.map Grid.ofRows
private theorem box12112_28_gram534_left_eq : splitChild? row12112Orientation.signs box12112_28_gram532_right 0 0 2 3 (84115708452944) false = box12112_28_gram534_left := by decide +kernel

private def box12112_28_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram532_right 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram534_right : Option (Grid 12) := box12112_28_gram534_rightRows.map Grid.ofRows
private theorem box12112_28_gram534_right_eq : splitChild? row12112Orientation.signs box12112_28_gram532_right 0 0 2 3 (84115708452944) true = box12112_28_gram534_right := by decide +kernel

private def box12112_28_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram534_left.bind (run row12112Orientation.signs 12 0x619881968692918281329271928671838163863261322130))).map Grid.toRows)
private def box12112_28_gram535_run0 : Option (Grid 12) := box12112_28_gram535_run0Rows.map Grid.ofRows
private theorem box12112_28_gram535_run0_eq : (box12112_28_gram534_left.bind (run row12112Orientation.signs 12 0x619881968692918281329271928671838163863261322130)) = box12112_28_gram535_run0 := by decide +kernel

private theorem box12112_28_gram535_run : box12112_28_gram534_left.bind (run row12112Orientation.signs 12 0x619881968692918281329271928671838163863261322130) = box12112_28_gram535_run0 :=
  box12112_28_gram535_run0_eq

def box12112_28_gram535 : Tree 12 := .close 12 0x619881968692918281329271928671838163863261322130
private theorem box12112_28_gram535_checked : box12112_28_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram534_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram535_run (by decide +kernel)

private def box12112_28_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram534_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_28_gram536_run0 : Option (Grid 12) := box12112_28_gram536_run0Rows.map Grid.ofRows
private theorem box12112_28_gram536_run0_eq : (box12112_28_gram534_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_28_gram536_run0 := by decide +kernel

private theorem box12112_28_gram536_run : box12112_28_gram534_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_28_gram536_run0 :=
  box12112_28_gram536_run0_eq

def box12112_28_gram536 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_28_gram536_checked : box12112_28_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram536_run (by decide +kernel)

def box12112_28_gram534 : Tree 12 := .split 0 0x0 2 3 (84115708452944) box12112_28_gram535 box12112_28_gram536
private theorem box12112_28_gram534_checked : box12112_28_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram532_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram534_run box12112_28_gram534_left_eq box12112_28_gram534_right_eq box12112_28_gram535_checked box12112_28_gram536_checked

def box12112_28_gram532 : Tree 12 := .split 4 0x9271918386739362 2 8 (-107688636678230) box12112_28_gram533 box12112_28_gram534
private theorem box12112_28_gram532_checked : box12112_28_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram532_run box12112_28_gram532_left_eq box12112_28_gram532_right_eq box12112_28_gram533_checked box12112_28_gram534_checked

private def box12112_28_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram531_right.bind (run row12112Orientation.signs 3 0x768386739362))).map Grid.toRows)
private def box12112_28_gram537_run0 : Option (Grid 12) := box12112_28_gram537_run0Rows.map Grid.ofRows
private theorem box12112_28_gram537_run0_eq : (box12112_28_gram531_right.bind (run row12112Orientation.signs 3 0x768386739362)) = box12112_28_gram537_run0 := by decide +kernel

private theorem box12112_28_gram537_run : box12112_28_gram531_right.bind (run row12112Orientation.signs 3 0x768386739362) = box12112_28_gram537_run0 :=
  box12112_28_gram537_run0_eq

private def box12112_28_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram537_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram537_left : Option (Grid 12) := box12112_28_gram537_leftRows.map Grid.ofRows
private theorem box12112_28_gram537_left_eq : splitChild? row12112Orientation.signs box12112_28_gram537_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram537_left := by decide +kernel

private def box12112_28_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram537_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram537_right : Option (Grid 12) := box12112_28_gram537_rightRows.map Grid.ofRows
private theorem box12112_28_gram537_right_eq : splitChild? row12112Orientation.signs box12112_28_gram537_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram537_right := by decide +kernel

private def box12112_28_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram537_left.bind (run row12112Orientation.signs 14 0x92868692863292718296928686929172927192867283918386328132))).map Grid.toRows)
private def box12112_28_gram538_run0 : Option (Grid 12) := box12112_28_gram538_run0Rows.map Grid.ofRows
private theorem box12112_28_gram538_run0_eq : (box12112_28_gram537_left.bind (run row12112Orientation.signs 14 0x92868692863292718296928686929172927192867283918386328132)) = box12112_28_gram538_run0 := by decide +kernel

private theorem box12112_28_gram538_run : box12112_28_gram537_left.bind (run row12112Orientation.signs 14 0x92868692863292718296928686929172927192867283918386328132) = box12112_28_gram538_run0 :=
  box12112_28_gram538_run0_eq

def box12112_28_gram538 : Tree 12 := .close 14 0x92868692863292718296928686929172927192867283918386328132
private theorem box12112_28_gram538_checked : box12112_28_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram538_run (by decide +kernel)

private theorem box12112_28_gram539_run : box12112_28_gram537_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram537_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram537_right

private def box12112_28_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram537_right 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram539_left : Option (Grid 12) := box12112_28_gram539_leftRows.map Grid.ofRows
private theorem box12112_28_gram539_left_eq : splitChild? row12112Orientation.signs box12112_28_gram537_right 0 0 2 3 (84115708452944) false = box12112_28_gram539_left := by decide +kernel

private def box12112_28_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram537_right 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram539_right : Option (Grid 12) := box12112_28_gram539_rightRows.map Grid.ofRows
private theorem box12112_28_gram539_right_eq : splitChild? row12112Orientation.signs box12112_28_gram537_right 0 0 2 3 (84115708452944) true = box12112_28_gram539_right := by decide +kernel

private def box12112_28_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram539_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b372936290628632803292719071a25180319286b2768673b263518276326532813271327032a19476837283918353829362b16290628152863281326132513260322130))).map Grid.toRows)
private def box12112_28_gram540_run0 : Option (Grid 12) := box12112_28_gram540_run0Rows.map Grid.ofRows
private theorem box12112_28_gram540_run0_eq : (box12112_28_gram539_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b372936290628632803292719071a25180319286b2768673b263518276326532813271327032a19476837283918353829362b16290628152863281326132513260322130)) = box12112_28_gram540_run0 := by decide +kernel

private def box12112_28_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram540_run0.bind (run row12112Orientation.signs 21 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b3729362))).map Grid.toRows)
private def box12112_28_gram540_run32 : Option (Grid 12) := box12112_28_gram540_run32Rows.map Grid.ofRows
private theorem box12112_28_gram540_run32_eq : (box12112_28_gram540_run0.bind (run row12112Orientation.signs 21 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b3729362)) = box12112_28_gram540_run32 := by decide +kernel

private theorem box12112_28_gram540_run : box12112_28_gram539_left.bind (run row12112Orientation.signs 53 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b372936290628632803292719071a25180319286b2768673b263518276326532813271327032a19476837283918353829362b16290628152863281326132513260322130) = box12112_28_gram540_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b372936290628632803292719071a25180319286b2768673b263518276326532813271327032a19476837283918353829362b16290628152863281326132513260322130 box12112_28_gram540_run0_eq (box12112_28_gram540_run32_eq)

def box12112_28_gram540 : Tree 12 := .close 53 0x71b6b1a5a1947683b563a9826582b372b1729271a251a82186909086a1949183b263a9829082b372936290628632803292719071a25180319286b2768673b263518276326532813271327032a19476837283918353829362b16290628152863281326132513260322130
private theorem box12112_28_gram540_checked : box12112_28_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram540_run (by decide +kernel)

private def box12112_28_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram539_right.bind (run row12112Orientation.signs 25 0x8096906580639582658250828632907186908296906370639362927190719031928676837283918370638632813260322130))).map Grid.toRows)
private def box12112_28_gram541_run0 : Option (Grid 12) := box12112_28_gram541_run0Rows.map Grid.ofRows
private theorem box12112_28_gram541_run0_eq : (box12112_28_gram539_right.bind (run row12112Orientation.signs 25 0x8096906580639582658250828632907186908296906370639362927190719031928676837283918370638632813260322130)) = box12112_28_gram541_run0 := by decide +kernel

private theorem box12112_28_gram541_run : box12112_28_gram539_right.bind (run row12112Orientation.signs 25 0x8096906580639582658250828632907186908296906370639362927190719031928676837283918370638632813260322130) = box12112_28_gram541_run0 :=
  box12112_28_gram541_run0_eq

def box12112_28_gram541 : Tree 12 := .close 25 0x8096906580639582658250828632907186908296906370639362927190719031928676837283918370638632813260322130
private theorem box12112_28_gram541_checked : box12112_28_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram541_run (by decide +kernel)

def box12112_28_gram539 : Tree 12 := .split 0 0x0 2 3 (84115708452944) box12112_28_gram540 box12112_28_gram541
private theorem box12112_28_gram539_checked : box12112_28_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram539_run box12112_28_gram539_left_eq box12112_28_gram539_right_eq box12112_28_gram540_checked box12112_28_gram541_checked

def box12112_28_gram537 : Tree 12 := .split 3 0x768386739362 2 8 (-107688636678230) box12112_28_gram538 box12112_28_gram539
private theorem box12112_28_gram537_checked : box12112_28_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram531_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram537_run box12112_28_gram537_left_eq box12112_28_gram537_right_eq box12112_28_gram538_checked box12112_28_gram539_checked

def box12112_28_gram531 : Tree 12 := .split 11 0x92719183936292715120728350638632813260322130 3 6 (-14329785043531) box12112_28_gram532 box12112_28_gram537
private theorem box12112_28_gram531_checked : box12112_28_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram531_run box12112_28_gram531_left_eq box12112_28_gram531_right_eq box12112_28_gram532_checked box12112_28_gram537_checked

def box12112_28_gram515 : Tree 12 := .split 0 0x0 2 3 (76210373282339) box12112_28_gram516 box12112_28_gram531
private theorem box12112_28_gram515_checked : box12112_28_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram515_run box12112_28_gram515_left_eq box12112_28_gram515_right_eq box12112_28_gram516_checked box12112_28_gram531_checked

private def box12112_28_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram514_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram542_run0 : Option (Grid 12) := box12112_28_gram542_run0Rows.map Grid.ofRows
private theorem box12112_28_gram542_run0_eq : (box12112_28_gram514_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram542_run0 := by decide +kernel

private theorem box12112_28_gram542_run : box12112_28_gram514_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram542_run0 :=
  box12112_28_gram542_run0_eq

private def box12112_28_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram542_run0 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram542_left : Option (Grid 12) := box12112_28_gram542_leftRows.map Grid.ofRows
private theorem box12112_28_gram542_left_eq : splitChild? row12112Orientation.signs box12112_28_gram542_run0 0 0 2 3 (76210373282339) false = box12112_28_gram542_left := by decide +kernel

private def box12112_28_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram542_run0 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram542_right : Option (Grid 12) := box12112_28_gram542_rightRows.map Grid.ofRows
private theorem box12112_28_gram542_right_eq : splitChild? row12112Orientation.signs box12112_28_gram542_run0 0 0 2 3 (76210373282339) true = box12112_28_gram542_right := by decide +kernel

private def box12112_28_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram542_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b276b1657683863242107283516286526532813261322130))).map Grid.toRows)
private def box12112_28_gram543_run0 : Option (Grid 12) := box12112_28_gram543_run0Rows.map Grid.ofRows
private theorem box12112_28_gram543_run0_eq : (box12112_28_gram542_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b276b1657683863242107283516286526532813261322130)) = box12112_28_gram543_run0 := by decide +kernel

private theorem box12112_28_gram543_run : box12112_28_gram542_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b276b1657683863242107283516286526532813261322130) = box12112_28_gram543_run0 :=
  box12112_28_gram543_run0_eq

private def box12112_28_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram543_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram543_left : Option (Grid 12) := box12112_28_gram543_leftRows.map Grid.ofRows
private theorem box12112_28_gram543_left_eq : splitChild? row12112Orientation.signs box12112_28_gram543_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram543_left := by decide +kernel

private def box12112_28_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram543_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram543_right : Option (Grid 12) := box12112_28_gram543_rightRows.map Grid.ofRows
private theorem box12112_28_gram543_right_eq : splitChild? row12112Orientation.signs box12112_28_gram543_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram543_right := by decide +kernel

private theorem box12112_28_gram544_run : box12112_28_gram543_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram543_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram543_left

private def box12112_28_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram543_left 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram544_left : Option (Grid 12) := box12112_28_gram544_leftRows.map Grid.ofRows
private theorem box12112_28_gram544_left_eq : splitChild? row12112Orientation.signs box12112_28_gram543_left 0 0 2 8 (-85142843986939) false = box12112_28_gram544_left := by decide +kernel

private def box12112_28_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram543_left 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram544_right : Option (Grid 12) := box12112_28_gram544_rightRows.map Grid.ofRows
private theorem box12112_28_gram544_right_eq : splitChild? row12112Orientation.signs box12112_28_gram543_left 0 0 2 8 (-85142843986939) true = box12112_28_gram544_right := by decide +kernel

private theorem box12112_28_gram545_run : box12112_28_gram544_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram544_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram544_left

private def box12112_28_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram544_left 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram545_left : Option (Grid 12) := box12112_28_gram545_leftRows.map Grid.ofRows
private theorem box12112_28_gram545_left_eq : splitChild? row12112Orientation.signs box12112_28_gram544_left 0 0 2 3 (68305038111734) false = box12112_28_gram545_left := by decide +kernel

private def box12112_28_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram544_left 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram545_right : Option (Grid 12) := box12112_28_gram545_rightRows.map Grid.ofRows
private theorem box12112_28_gram545_right_eq : splitChild? row12112Orientation.signs box12112_28_gram544_left 0 0 2 3 (68305038111734) true = box12112_28_gram545_right := by decide +kernel

private def box12112_28_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram545_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130))).map Grid.toRows)
private def box12112_28_gram546_run0 : Option (Grid 12) := box12112_28_gram546_run0Rows.map Grid.ofRows
private theorem box12112_28_gram546_run0_eq : (box12112_28_gram545_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130)) = box12112_28_gram546_run0 := by decide +kernel

private theorem box12112_28_gram546_run : box12112_28_gram545_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130) = box12112_28_gram546_run0 :=
  box12112_28_gram546_run0_eq

def box12112_28_gram546 : Tree 12 := .close 10 0x6194918464839182438184618632813261322130
private theorem box12112_28_gram546_checked : box12112_28_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram546_run (by decide +kernel)

private def box12112_28_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram545_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130))).map Grid.toRows)
private def box12112_28_gram547_run0 : Option (Grid 12) := box12112_28_gram547_run0Rows.map Grid.ofRows
private theorem box12112_28_gram547_run0_eq : (box12112_28_gram545_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130)) = box12112_28_gram547_run0 := by decide +kernel

private theorem box12112_28_gram547_run : box12112_28_gram545_right.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382813261322130) = box12112_28_gram547_run0 :=
  box12112_28_gram547_run0_eq

def box12112_28_gram547 : Tree 12 := .close 11 0x61949184648384539182438184615382813261322130
private theorem box12112_28_gram547_checked : box12112_28_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram547_run (by decide +kernel)

def box12112_28_gram545 : Tree 12 := .split 0 0x0 2 3 (68305038111734) box12112_28_gram546 box12112_28_gram547
private theorem box12112_28_gram545_checked : box12112_28_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram545_run box12112_28_gram545_left_eq box12112_28_gram545_right_eq box12112_28_gram546_checked box12112_28_gram547_checked

private def box12112_28_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram544_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632))).map Grid.toRows)
private def box12112_28_gram548_run0 : Option (Grid 12) := box12112_28_gram548_run0Rows.map Grid.ofRows
private theorem box12112_28_gram548_run0_eq : (box12112_28_gram544_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632)) = box12112_28_gram548_run0 := by decide +kernel

private theorem box12112_28_gram548_run : box12112_28_gram544_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632) = box12112_28_gram548_run0 :=
  box12112_28_gram548_run0_eq

def box12112_28_gram548 : Tree 12 := .close 6 0x819491828421928642858632
private theorem box12112_28_gram548_checked : box12112_28_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram548_run (by decide +kernel)

def box12112_28_gram544 : Tree 12 := .split 0 0x0 2 8 (-85142843986939) box12112_28_gram545 box12112_28_gram548
private theorem box12112_28_gram544_checked : box12112_28_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram544_run box12112_28_gram544_left_eq box12112_28_gram544_right_eq box12112_28_gram545_checked box12112_28_gram548_checked

private def box12112_28_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram543_right.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b8326532b387538676b3b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b387b873b8638632653261326032))).map Grid.toRows)
private def box12112_28_gram549_run0 : Option (Grid 12) := box12112_28_gram549_run0Rows.map Grid.ofRows
private theorem box12112_28_gram549_run0_eq : (box12112_28_gram543_right.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b8326532b387538676b3b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b387b873b8638632653261326032)) = box12112_28_gram549_run0 := by decide +kernel

private def box12112_28_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram549_run0.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b3875386))).map Grid.toRows)
private def box12112_28_gram549_run32 : Option (Grid 12) := box12112_28_gram549_run32Rows.map Grid.ofRows
private theorem box12112_28_gram549_run32_eq : (box12112_28_gram549_run0.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b3875386)) = box12112_28_gram549_run32 := by decide +kernel

private def box12112_28_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram549_run32.bind (run row12112Orientation.signs 12 0x643242818461864184314321648043104031806343b24251))).map Grid.toRows)
private def box12112_28_gram549_run64 : Option (Grid 12) := box12112_28_gram549_run64Rows.map Grid.ofRows
private theorem box12112_28_gram549_run64_eq : (box12112_28_gram549_run32.bind (run row12112Orientation.signs 12 0x643242818461864184314321648043104031806343b24251)) = box12112_28_gram549_run64 := by decide +kernel

private theorem box12112_28_gram549_run : box12112_28_gram543_right.bind (run row12112Orientation.signs 76 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b8326532b387538676b3b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b387b873b8638632653261326032) = box12112_28_gram549_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b8326532b387538676b3b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b387b873b8638632653261326032 box12112_28_gram549_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b3875386 box12112_28_gram549_run32_eq (box12112_28_gram549_run64_eq))

def box12112_28_gram549 : Tree 12 := .close 76 0x643242818461864184314321648043104031806343b2425151bab38754969586b563b263a152b8326532b1325132b3875386a285b8738673b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b8326532b387538676b3b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b387b873b8638632653261326032
private theorem box12112_28_gram549_checked : box12112_28_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram549_run (by decide +kernel)

def box12112_28_gram543 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b276b1657683863242107283516286526532813261322130 3 6 (-14329785043531) box12112_28_gram544 box12112_28_gram549
private theorem box12112_28_gram543_checked : box12112_28_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram543_run box12112_28_gram543_left_eq box12112_28_gram543_right_eq box12112_28_gram544_checked box12112_28_gram549_checked

private def box12112_28_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram542_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130))).map Grid.toRows)
private def box12112_28_gram550_run0 : Option (Grid 12) := box12112_28_gram550_run0Rows.map Grid.ofRows
private theorem box12112_28_gram550_run0_eq : (box12112_28_gram542_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130)) = box12112_28_gram550_run0 := by decide +kernel

private theorem box12112_28_gram550_run : box12112_28_gram542_right.bind (run row12112Orientation.signs 9 0x817371325120421072837263506360322130) = box12112_28_gram550_run0 :=
  box12112_28_gram550_run0_eq

private def box12112_28_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram550_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram550_left : Option (Grid 12) := box12112_28_gram550_leftRows.map Grid.ofRows
private theorem box12112_28_gram550_left_eq : splitChild? row12112Orientation.signs box12112_28_gram550_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram550_left := by decide +kernel

private def box12112_28_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram550_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram550_right : Option (Grid 12) := box12112_28_gram550_rightRows.map Grid.ofRows
private theorem box12112_28_gram550_right_eq : splitChild? row12112Orientation.signs box12112_28_gram550_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram550_right := by decide +kernel

private def box12112_28_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram550_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_28_gram551_run0 : Option (Grid 12) := box12112_28_gram551_run0Rows.map Grid.ofRows
private theorem box12112_28_gram551_run0_eq : (box12112_28_gram550_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_28_gram551_run0 := by decide +kernel

private theorem box12112_28_gram551_run : box12112_28_gram550_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_28_gram551_run0 :=
  box12112_28_gram551_run0_eq

private def box12112_28_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram551_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram551_left : Option (Grid 12) := box12112_28_gram551_leftRows.map Grid.ofRows
private theorem box12112_28_gram551_left_eq : splitChild? row12112Orientation.signs box12112_28_gram551_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram551_left := by decide +kernel

private def box12112_28_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram551_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram551_right : Option (Grid 12) := box12112_28_gram551_rightRows.map Grid.ofRows
private theorem box12112_28_gram551_right_eq : splitChild? row12112Orientation.signs box12112_28_gram551_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram551_right := by decide +kernel

private def box12112_28_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram551_left.bind (run row12112Orientation.signs 5 0x91829271728353828132))).map Grid.toRows)
private def box12112_28_gram552_run0 : Option (Grid 12) := box12112_28_gram552_run0Rows.map Grid.ofRows
private theorem box12112_28_gram552_run0_eq : (box12112_28_gram551_left.bind (run row12112Orientation.signs 5 0x91829271728353828132)) = box12112_28_gram552_run0 := by decide +kernel

private theorem box12112_28_gram552_run : box12112_28_gram551_left.bind (run row12112Orientation.signs 5 0x91829271728353828132) = box12112_28_gram552_run0 :=
  box12112_28_gram552_run0_eq

private def box12112_28_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram552_run0 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram552_left : Option (Grid 12) := box12112_28_gram552_leftRows.map Grid.ofRows
private theorem box12112_28_gram552_left_eq : splitChild? row12112Orientation.signs box12112_28_gram552_run0 0 0 2 3 (84115708452944) false = box12112_28_gram552_left := by decide +kernel

private def box12112_28_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram552_run0 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram552_right : Option (Grid 12) := box12112_28_gram552_rightRows.map Grid.ofRows
private theorem box12112_28_gram552_right_eq : splitChild? row12112Orientation.signs box12112_28_gram552_run0 0 0 2 3 (84115708452944) true = box12112_28_gram552_right := by decide +kernel

private def box12112_28_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram552_left.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_28_gram553_run0 : Option (Grid 12) := box12112_28_gram553_run0Rows.map Grid.ofRows
private theorem box12112_28_gram553_run0_eq : (box12112_28_gram552_left.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_28_gram553_run0 := by decide +kernel

private theorem box12112_28_gram553_run : box12112_28_gram552_left.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_28_gram553_run0 :=
  box12112_28_gram553_run0_eq

def box12112_28_gram553 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_28_gram553_checked : box12112_28_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram553_run (by decide +kernel)

private def box12112_28_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram552_right.bind (run row12112Orientation.signs 16 0x4362643242814251843143214310421054965182956265328132927140212130))).map Grid.toRows)
private def box12112_28_gram554_run0 : Option (Grid 12) := box12112_28_gram554_run0Rows.map Grid.ofRows
private theorem box12112_28_gram554_run0_eq : (box12112_28_gram552_right.bind (run row12112Orientation.signs 16 0x4362643242814251843143214310421054965182956265328132927140212130)) = box12112_28_gram554_run0 := by decide +kernel

private theorem box12112_28_gram554_run : box12112_28_gram552_right.bind (run row12112Orientation.signs 16 0x4362643242814251843143214310421054965182956265328132927140212130) = box12112_28_gram554_run0 :=
  box12112_28_gram554_run0_eq

def box12112_28_gram554 : Tree 12 := .close 16 0x4362643242814251843143214310421054965182956265328132927140212130
private theorem box12112_28_gram554_checked : box12112_28_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram554_run (by decide +kernel)

def box12112_28_gram552 : Tree 12 := .split 5 0x91829271728353828132 2 3 (84115708452944) box12112_28_gram553 box12112_28_gram554
private theorem box12112_28_gram552_checked : box12112_28_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram551_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram552_run box12112_28_gram552_left_eq box12112_28_gram552_right_eq box12112_28_gram553_checked box12112_28_gram554_checked

private def box12112_28_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram551_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_28_gram555_run0 : Option (Grid 12) := box12112_28_gram555_run0Rows.map Grid.ofRows
private theorem box12112_28_gram555_run0_eq : (box12112_28_gram551_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_28_gram555_run0 := by decide +kernel

private theorem box12112_28_gram555_run : box12112_28_gram551_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_28_gram555_run0 :=
  box12112_28_gram555_run0_eq

def box12112_28_gram555 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_28_gram555_checked : box12112_28_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram555_run (by decide +kernel)

def box12112_28_gram551 : Tree 12 := .split 1 0x8673 2 8 (-85142843986939) box12112_28_gram552 box12112_28_gram555
private theorem box12112_28_gram551_checked : box12112_28_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram551_run box12112_28_gram551_left_eq box12112_28_gram551_right_eq box12112_28_gram552_checked box12112_28_gram555_checked

private def box12112_28_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram550_right.bind (run row12112Orientation.signs 2 0x86737632))).map Grid.toRows)
private def box12112_28_gram556_run0 : Option (Grid 12) := box12112_28_gram556_run0Rows.map Grid.ofRows
private theorem box12112_28_gram556_run0_eq : (box12112_28_gram550_right.bind (run row12112Orientation.signs 2 0x86737632)) = box12112_28_gram556_run0 := by decide +kernel

private theorem box12112_28_gram556_run : box12112_28_gram550_right.bind (run row12112Orientation.signs 2 0x86737632) = box12112_28_gram556_run0 :=
  box12112_28_gram556_run0_eq

private def box12112_28_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram556_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram556_left : Option (Grid 12) := box12112_28_gram556_leftRows.map Grid.ofRows
private theorem box12112_28_gram556_left_eq : splitChild? row12112Orientation.signs box12112_28_gram556_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram556_left := by decide +kernel

private def box12112_28_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram556_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram556_right : Option (Grid 12) := box12112_28_gram556_rightRows.map Grid.ofRows
private theorem box12112_28_gram556_right_eq : splitChild? row12112Orientation.signs box12112_28_gram556_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram556_right := by decide +kernel

private def box12112_28_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram556_left.bind (run row12112Orientation.signs 6 0x918292867283658286328132))).map Grid.toRows)
private def box12112_28_gram557_run0 : Option (Grid 12) := box12112_28_gram557_run0Rows.map Grid.ofRows
private theorem box12112_28_gram557_run0_eq : (box12112_28_gram556_left.bind (run row12112Orientation.signs 6 0x918292867283658286328132)) = box12112_28_gram557_run0 := by decide +kernel

private theorem box12112_28_gram557_run : box12112_28_gram556_left.bind (run row12112Orientation.signs 6 0x918292867283658286328132) = box12112_28_gram557_run0 :=
  box12112_28_gram557_run0_eq

private def box12112_28_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram557_run0 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram557_left : Option (Grid 12) := box12112_28_gram557_leftRows.map Grid.ofRows
private theorem box12112_28_gram557_left_eq : splitChild? row12112Orientation.signs box12112_28_gram557_run0 0 0 2 3 (84115708452944) false = box12112_28_gram557_left := by decide +kernel

private def box12112_28_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram557_run0 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram557_right : Option (Grid 12) := box12112_28_gram557_rightRows.map Grid.ofRows
private theorem box12112_28_gram557_right_eq : splitChild? row12112Orientation.signs box12112_28_gram557_run0 0 0 2 3 (84115708452944) true = box12112_28_gram557_right := by decide +kernel

private def box12112_28_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram557_left.bind (run row12112Orientation.signs 10 0x6194918464838453438184615382863281326132))).map Grid.toRows)
private def box12112_28_gram558_run0 : Option (Grid 12) := box12112_28_gram558_run0Rows.map Grid.ofRows
private theorem box12112_28_gram558_run0_eq : (box12112_28_gram557_left.bind (run row12112Orientation.signs 10 0x6194918464838453438184615382863281326132)) = box12112_28_gram558_run0 := by decide +kernel

private theorem box12112_28_gram558_run : box12112_28_gram557_left.bind (run row12112Orientation.signs 10 0x6194918464838453438184615382863281326132) = box12112_28_gram558_run0 :=
  box12112_28_gram558_run0_eq

def box12112_28_gram558 : Tree 12 := .close 10 0x6194918464838453438184615382863281326132
private theorem box12112_28_gram558_checked : box12112_28_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram557_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram558_run (by decide +kernel)

private def box12112_28_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram557_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130))).map Grid.toRows)
private def box12112_28_gram559_run0 : Option (Grid 12) := box12112_28_gram559_run0Rows.map Grid.ofRows
private theorem box12112_28_gram559_run0_eq : (box12112_28_gram557_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130)) = box12112_28_gram559_run0 := by decide +kernel

private theorem box12112_28_gram559_run : box12112_28_gram557_right.bind (run row12112Orientation.signs 17 0x43626432428142518431432143104210549651829562653281325132927140212130) = box12112_28_gram559_run0 :=
  box12112_28_gram559_run0_eq

def box12112_28_gram559 : Tree 12 := .close 17 0x43626432428142518431432143104210549651829562653281325132927140212130
private theorem box12112_28_gram559_checked : box12112_28_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram559_run (by decide +kernel)

def box12112_28_gram557 : Tree 12 := .split 6 0x918292867283658286328132 2 3 (84115708452944) box12112_28_gram558 box12112_28_gram559
private theorem box12112_28_gram557_checked : box12112_28_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram556_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram557_run box12112_28_gram557_left_eq box12112_28_gram557_right_eq box12112_28_gram558_checked box12112_28_gram559_checked

private def box12112_28_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram556_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_28_gram560_run0 : Option (Grid 12) := box12112_28_gram560_run0Rows.map Grid.ofRows
private theorem box12112_28_gram560_run0_eq : (box12112_28_gram556_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_28_gram560_run0 := by decide +kernel

private theorem box12112_28_gram560_run : box12112_28_gram556_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_28_gram560_run0 :=
  box12112_28_gram560_run0_eq

def box12112_28_gram560 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_28_gram560_checked : box12112_28_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram560_run (by decide +kernel)

def box12112_28_gram556 : Tree 12 := .split 2 0x86737632 2 8 (-85142843986939) box12112_28_gram557 box12112_28_gram560
private theorem box12112_28_gram556_checked : box12112_28_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram556_run box12112_28_gram556_left_eq box12112_28_gram556_right_eq box12112_28_gram557_checked box12112_28_gram560_checked

def box12112_28_gram550 : Tree 12 := .split 9 0x817371325120421072837263506360322130 3 6 (-14329785043531) box12112_28_gram551 box12112_28_gram556
private theorem box12112_28_gram550_checked : box12112_28_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram550_run box12112_28_gram550_left_eq box12112_28_gram550_right_eq box12112_28_gram551_checked box12112_28_gram556_checked

def box12112_28_gram542 : Tree 12 := .split 1 0x4285 2 3 (76210373282339) box12112_28_gram543 box12112_28_gram550
private theorem box12112_28_gram542_checked : box12112_28_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram514_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram542_run box12112_28_gram542_left_eq box12112_28_gram542_right_eq box12112_28_gram543_checked box12112_28_gram550_checked

def box12112_28_gram514 : Tree 12 := .split 1 0x7263 2 8 (-96415740332584) box12112_28_gram515 box12112_28_gram542
theorem box12112_28_gram514_checked : box12112_28_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram514_run box12112_28_gram514_left_eq box12112_28_gram514_right_eq box12112_28_gram515_checked box12112_28_gram542_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
