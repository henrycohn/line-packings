module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram501_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_26_gram547_run0 : Option (Grid 12) := box12112_26_gram547_run0Rows.map Grid.ofRows
private theorem box12112_26_gram547_run0_eq : (box12112_26_gram501_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_26_gram547_run0 := by decide +kernel

private theorem box12112_26_gram547_run : box12112_26_gram501_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_26_gram547_run0 :=
  box12112_26_gram547_run0_eq

private def box12112_26_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram547_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram547_left : Option (Grid 12) := box12112_26_gram547_leftRows.map Grid.ofRows
private theorem box12112_26_gram547_left_eq : splitChild? row12112Orientation.signs box12112_26_gram547_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram547_left := by decide +kernel

private def box12112_26_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram547_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram547_right : Option (Grid 12) := box12112_26_gram547_rightRows.map Grid.ofRows
private theorem box12112_26_gram547_right_eq : splitChild? row12112Orientation.signs box12112_26_gram547_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram547_right := by decide +kernel

private theorem box12112_26_gram548_run : box12112_26_gram547_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram547_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram547_left

private def box12112_26_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram547_left 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram548_left : Option (Grid 12) := box12112_26_gram548_leftRows.map Grid.ofRows
private theorem box12112_26_gram548_left_eq : splitChild? row12112Orientation.signs box12112_26_gram547_left 0 0 2 3 (75319725583181) false = box12112_26_gram548_left := by decide +kernel

private def box12112_26_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram547_left 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram548_right : Option (Grid 12) := box12112_26_gram548_rightRows.map Grid.ofRows
private theorem box12112_26_gram548_right_eq : splitChild? row12112Orientation.signs box12112_26_gram547_left 0 0 2 3 (75319725583181) true = box12112_26_gram548_right := by decide +kernel

private def box12112_26_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram548_left.bind (run row12112Orientation.signs 3 0x815251322130))).map Grid.toRows)
private def box12112_26_gram549_run0 : Option (Grid 12) := box12112_26_gram549_run0Rows.map Grid.ofRows
private theorem box12112_26_gram549_run0_eq : (box12112_26_gram548_left.bind (run row12112Orientation.signs 3 0x815251322130)) = box12112_26_gram549_run0 := by decide +kernel

private theorem box12112_26_gram549_run : box12112_26_gram548_left.bind (run row12112Orientation.signs 3 0x815251322130) = box12112_26_gram549_run0 :=
  box12112_26_gram549_run0_eq

private def box12112_26_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram549_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram549_left : Option (Grid 12) := box12112_26_gram549_leftRows.map Grid.ofRows
private theorem box12112_26_gram549_left_eq : splitChild? row12112Orientation.signs box12112_26_gram549_run0 0 0 3 6 (8315320747142) false = box12112_26_gram549_left := by decide +kernel

private def box12112_26_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram549_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram549_right : Option (Grid 12) := box12112_26_gram549_rightRows.map Grid.ofRows
private theorem box12112_26_gram549_right_eq : splitChild? row12112Orientation.signs box12112_26_gram549_run0 0 0 3 6 (8315320747142) true = box12112_26_gram549_right := by decide +kernel

private def box12112_26_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram549_left.bind (run row12112Orientation.signs 2 0x7263b162))).map Grid.toRows)
private def box12112_26_gram550_run0 : Option (Grid 12) := box12112_26_gram550_run0Rows.map Grid.ofRows
private theorem box12112_26_gram550_run0_eq : (box12112_26_gram549_left.bind (run row12112Orientation.signs 2 0x7263b162)) = box12112_26_gram550_run0 := by decide +kernel

private theorem box12112_26_gram550_run : box12112_26_gram549_left.bind (run row12112Orientation.signs 2 0x7263b162) = box12112_26_gram550_run0 :=
  box12112_26_gram550_run0_eq

private def box12112_26_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram550_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram550_left : Option (Grid 12) := box12112_26_gram550_leftRows.map Grid.ofRows
private theorem box12112_26_gram550_left_eq : splitChild? row12112Orientation.signs box12112_26_gram550_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram550_left := by decide +kernel

private def box12112_26_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram550_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram550_right : Option (Grid 12) := box12112_26_gram550_rightRows.map Grid.ofRows
private theorem box12112_26_gram550_right_eq : splitChild? row12112Orientation.signs box12112_26_gram550_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram550_right := by decide +kernel

private def box12112_26_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram550_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382))).map Grid.toRows)
private def box12112_26_gram551_run0 : Option (Grid 12) := box12112_26_gram551_run0Rows.map Grid.ofRows
private theorem box12112_26_gram551_run0_eq : (box12112_26_gram550_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382)) = box12112_26_gram551_run0 := by decide +kernel

private theorem box12112_26_gram551_run : box12112_26_gram550_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382) = box12112_26_gram551_run0 :=
  box12112_26_gram551_run0_eq

private def box12112_26_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram551_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram551_left : Option (Grid 12) := box12112_26_gram551_leftRows.map Grid.ofRows
private theorem box12112_26_gram551_left_eq : splitChild? row12112Orientation.signs box12112_26_gram551_run0 0 0 2 3 (67380153336372) false = box12112_26_gram551_left := by decide +kernel

private def box12112_26_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram551_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram551_right : Option (Grid 12) := box12112_26_gram551_rightRows.map Grid.ofRows
private theorem box12112_26_gram551_right_eq : splitChild? row12112Orientation.signs box12112_26_gram551_run0 0 0 2 3 (67380153336372) true = box12112_26_gram551_right := by decide +kernel

private def box12112_26_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram551_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130))).map Grid.toRows)
private def box12112_26_gram552_run0 : Option (Grid 12) := box12112_26_gram552_run0Rows.map Grid.ofRows
private theorem box12112_26_gram552_run0_eq : (box12112_26_gram551_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130)) = box12112_26_gram552_run0 := by decide +kernel

private theorem box12112_26_gram552_run : box12112_26_gram551_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130) = box12112_26_gram552_run0 :=
  box12112_26_gram552_run0_eq

def box12112_26_gram552 : Tree 12 := .close 22 0xb172713272b1b1a5a19472839183b563b263658253825182b372936286326532b13281327132513292712130
private theorem box12112_26_gram552_checked : box12112_26_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram551_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram552_run (by decide +kernel)

private def box12112_26_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram551_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132513292712130))).map Grid.toRows)
private def box12112_26_gram553_run0 : Option (Grid 12) := box12112_26_gram553_run0Rows.map Grid.ofRows
private theorem box12112_26_gram553_run0_eq : (box12112_26_gram551_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132513292712130)) = box12112_26_gram553_run0 := by decide +kernel

private theorem box12112_26_gram553_run : box12112_26_gram551_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132513292712130) = box12112_26_gram553_run0 :=
  box12112_26_gram553_run0_eq

def box12112_26_gram553 : Tree 12 := .close 24 0xb1a5a194b563a9829182b372b172653271329271a2519286a1947283b263538291825182b37286328132513292712130
private theorem box12112_26_gram553_checked : box12112_26_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram551_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram553_run (by decide +kernel)

def box12112_26_gram551 : Tree 12 := .split 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382 2 3 (67380153336372) box12112_26_gram552 box12112_26_gram553
private theorem box12112_26_gram551_checked : box12112_26_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram550_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram551_run box12112_26_gram551_left_eq box12112_26_gram551_right_eq box12112_26_gram552_checked box12112_26_gram553_checked

private def box12112_26_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram550_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382))).map Grid.toRows)
private def box12112_26_gram554_run0 : Option (Grid 12) := box12112_26_gram554_run0Rows.map Grid.ofRows
private theorem box12112_26_gram554_run0_eq : (box12112_26_gram550_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382)) = box12112_26_gram554_run0 := by decide +kernel

private theorem box12112_26_gram554_run : box12112_26_gram550_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382) = box12112_26_gram554_run0 :=
  box12112_26_gram554_run0_eq

private def box12112_26_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram554_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram554_left : Option (Grid 12) := box12112_26_gram554_leftRows.map Grid.ofRows
private theorem box12112_26_gram554_left_eq : splitChild? row12112Orientation.signs box12112_26_gram554_run0 0 0 2 3 (67380153336372) false = box12112_26_gram554_left := by decide +kernel

private def box12112_26_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram554_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram554_right : Option (Grid 12) := box12112_26_gram554_rightRows.map Grid.ofRows
private theorem box12112_26_gram554_right_eq : splitChild? row12112Orientation.signs box12112_26_gram554_run0 0 0 2 3 (67380153336372) true = box12112_26_gram554_right := by decide +kernel

private def box12112_26_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram554_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563918251826532b13281322130))).map Grid.toRows)
private def box12112_26_gram555_run0 : Option (Grid 12) := box12112_26_gram555_run0Rows.map Grid.ofRows
private theorem box12112_26_gram555_run0_eq : (box12112_26_gram554_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563918251826532b13281322130)) = box12112_26_gram555_run0 := by decide +kernel

private theorem box12112_26_gram555_run : box12112_26_gram554_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b563918251826532b13281322130) = box12112_26_gram555_run0 :=
  box12112_26_gram555_run0_eq

def box12112_26_gram555 : Tree 12 := .close 12 0x21b7b1a5a19472837183b563918251826532b13281322130
private theorem box12112_26_gram555_checked : box12112_26_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram554_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram555_run (by decide +kernel)

private def box12112_26_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram554_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_26_gram556_run0 : Option (Grid 12) := box12112_26_gram556_run0Rows.map Grid.ofRows
private theorem box12112_26_gram556_run0_eq : (box12112_26_gram554_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263538291825182b3726532b132813251322130)) = box12112_26_gram556_run0 := by decide +kernel

private theorem box12112_26_gram556_run : box12112_26_gram554_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263538291825182b3726532b132813251322130) = box12112_26_gram556_run0 :=
  box12112_26_gram556_run0_eq

def box12112_26_gram556 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b263538291825182b3726532b132813251322130
private theorem box12112_26_gram556_checked : box12112_26_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram554_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram556_run (by decide +kernel)

def box12112_26_gram554 : Tree 12 := .split 9 0xb263b372b263b372b263b372b26372835382 2 3 (67380153336372) box12112_26_gram555 box12112_26_gram556
private theorem box12112_26_gram554_checked : box12112_26_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram550_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram554_run box12112_26_gram554_left_eq box12112_26_gram554_right_eq box12112_26_gram555_checked box12112_26_gram556_checked

def box12112_26_gram550 : Tree 12 := .split 2 0x7263b162 2 8 (-106910469005981) box12112_26_gram551 box12112_26_gram554
private theorem box12112_26_gram550_checked : box12112_26_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram549_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram550_run box12112_26_gram550_left_eq box12112_26_gram550_right_eq box12112_26_gram551_checked box12112_26_gram554_checked

private def box12112_26_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram549_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132))).map Grid.toRows)
private def box12112_26_gram557_run0 : Option (Grid 12) := box12112_26_gram557_run0Rows.map Grid.ofRows
private theorem box12112_26_gram557_run0_eq : (box12112_26_gram549_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132)) = box12112_26_gram557_run0 := by decide +kernel

private theorem box12112_26_gram557_run : box12112_26_gram549_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132) = box12112_26_gram557_run0 :=
  box12112_26_gram557_run0_eq

private def box12112_26_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram557_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram557_left : Option (Grid 12) := box12112_26_gram557_leftRows.map Grid.ofRows
private theorem box12112_26_gram557_left_eq : splitChild? row12112Orientation.signs box12112_26_gram557_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram557_left := by decide +kernel

private def box12112_26_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram557_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram557_right : Option (Grid 12) := box12112_26_gram557_rightRows.map Grid.ofRows
private theorem box12112_26_gram557_right_eq : splitChild? row12112Orientation.signs box12112_26_gram557_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram557_right := by decide +kernel

private def box12112_26_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram557_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3727132b276768372837263863276839183936286528152653251329271728353828132))).map Grid.toRows)
private def box12112_26_gram558_run0 : Option (Grid 12) := box12112_26_gram558_run0Rows.map Grid.ofRows
private theorem box12112_26_gram558_run0_eq : (box12112_26_gram557_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3727132b276768372837263863276839183936286528152653251329271728353828132)) = box12112_26_gram558_run0 := by decide +kernel

private theorem box12112_26_gram558_run : box12112_26_gram557_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3727132b276768372837263863276839183936286528152653251329271728353828132) = box12112_26_gram558_run0 :=
  box12112_26_gram558_run0_eq

private def box12112_26_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram558_run0 0 0 2 3 (67380153336372) false).map Grid.toRows)
private def box12112_26_gram558_left : Option (Grid 12) := box12112_26_gram558_leftRows.map Grid.ofRows
private theorem box12112_26_gram558_left_eq : splitChild? row12112Orientation.signs box12112_26_gram558_run0 0 0 2 3 (67380153336372) false = box12112_26_gram558_left := by decide +kernel

private def box12112_26_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram558_run0 0 0 2 3 (67380153336372) true).map Grid.toRows)
private def box12112_26_gram558_right : Option (Grid 12) := box12112_26_gram558_rightRows.map Grid.ofRows
private theorem box12112_26_gram558_right_eq : splitChild? row12112Orientation.signs box12112_26_gram558_run0 0 0 2 3 (67380153336372) true = box12112_26_gram558_right := by decide +kernel

private def box12112_26_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram558_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130))).map Grid.toRows)
private def box12112_26_gram559_run0 : Option (Grid 12) := box12112_26_gram559_run0Rows.map Grid.ofRows
private theorem box12112_26_gram559_run0_eq : (box12112_26_gram558_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130)) = box12112_26_gram559_run0 := by decide +kernel

private theorem box12112_26_gram559_run : box12112_26_gram558_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130) = box12112_26_gram559_run0 :=
  box12112_26_gram559_run0_eq

def box12112_26_gram559 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b263538291825182b3726532813271322130
private theorem box12112_26_gram559_checked : box12112_26_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram558_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram559_run (by decide +kernel)

private def box12112_26_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram558_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram560_run0 : Option (Grid 12) := box12112_26_gram560_run0Rows.map Grid.ofRows
private theorem box12112_26_gram560_run0_eq : (box12112_26_gram558_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130)) = box12112_26_gram560_run0 := by decide +kernel

private theorem box12112_26_gram560_run : box12112_26_gram558_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130) = box12112_26_gram560_run0 :=
  box12112_26_gram560_run0_eq

def box12112_26_gram560 : Tree 12 := .close 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130
private theorem box12112_26_gram560_checked : box12112_26_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram560_run (by decide +kernel)

def box12112_26_gram558 : Tree 12 := .split 21 0xb263b372b263b3727132b276768372837263863276839183936286528152653251329271728353828132 2 3 (67380153336372) box12112_26_gram559 box12112_26_gram560
private theorem box12112_26_gram558_checked : box12112_26_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram558_run box12112_26_gram558_left_eq box12112_26_gram558_right_eq box12112_26_gram559_checked box12112_26_gram560_checked

private def box12112_26_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram557_right.bind (run row12112Orientation.signs 32 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385a285b873b863b563b26343b265324251b387549695865386a8b5b873b863b563b263b3726532b263b3725386b276428576837283806365829182518286328132))).map Grid.toRows)
private def box12112_26_gram561_run0 : Option (Grid 12) := box12112_26_gram561_run0Rows.map Grid.ofRows
private theorem box12112_26_gram561_run0_eq : (box12112_26_gram557_right.bind (run row12112Orientation.signs 32 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385a285b873b863b563b26343b265324251b387549695865386a8b5b873b863b563b263b3726532b263b3725386b276428576837283806365829182518286328132)) = box12112_26_gram561_run0 := by decide +kernel

private def box12112_26_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram561_run0.bind (run row12112Orientation.signs 30 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385))).map Grid.toRows)
private def box12112_26_gram561_run32 : Option (Grid 12) := box12112_26_gram561_run32Rows.map Grid.ofRows
private theorem box12112_26_gram561_run32_eq : (box12112_26_gram561_run0.bind (run row12112Orientation.signs 30 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385)) = box12112_26_gram561_run32 := by decide +kernel

private theorem box12112_26_gram561_run : box12112_26_gram557_right.bind (run row12112Orientation.signs 62 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385a285b873b863b563b26343b265324251b387549695865386a8b5b873b863b563b263b3726532b263b3725386b276428576837283806365829182518286328132) = box12112_26_gram561_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385a285b873b863b563b26343b265324251b387549695865386a8b5b873b863b563b263b3726532b263b3725386b276428576837283806365829182518286328132 box12112_26_gram561_run0_eq (box12112_26_gram561_run32_eq)

def box12112_26_gram561 : Tree 12 := .close 62 0x6541543143216480431054ba51bab1a46194b563845343b2a152b4326451403164804310421051bab263a25343b2a152b13240814031b387a3b5a385a285b873b863b563b26343b265324251b387549695865386a8b5b873b863b563b263b3726532b263b3725386b276428576837283806365829182518286328132
private theorem box12112_26_gram561_checked : box12112_26_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram557_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram561_run (by decide +kernel)

def box12112_26_gram557 : Tree 12 := .split 5 0x7263b163865265326132 2 8 (-106910469005981) box12112_26_gram558 box12112_26_gram561
private theorem box12112_26_gram557_checked : box12112_26_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram549_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram557_run box12112_26_gram557_left_eq box12112_26_gram557_right_eq box12112_26_gram558_checked box12112_26_gram561_checked

def box12112_26_gram549 : Tree 12 := .split 3 0x815251322130 3 6 (8315320747142) box12112_26_gram550 box12112_26_gram557
private theorem box12112_26_gram549_checked : box12112_26_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram549_run box12112_26_gram549_left_eq box12112_26_gram549_right_eq box12112_26_gram550_checked box12112_26_gram557_checked

private def box12112_26_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram548_right.bind (run row12112Orientation.signs 4 0x9271728372302130))).map Grid.toRows)
private def box12112_26_gram562_run0 : Option (Grid 12) := box12112_26_gram562_run0Rows.map Grid.ofRows
private theorem box12112_26_gram562_run0_eq : (box12112_26_gram548_right.bind (run row12112Orientation.signs 4 0x9271728372302130)) = box12112_26_gram562_run0 := by decide +kernel

private theorem box12112_26_gram562_run : box12112_26_gram548_right.bind (run row12112Orientation.signs 4 0x9271728372302130) = box12112_26_gram562_run0 :=
  box12112_26_gram562_run0_eq

private def box12112_26_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram562_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram562_left : Option (Grid 12) := box12112_26_gram562_leftRows.map Grid.ofRows
private theorem box12112_26_gram562_left_eq : splitChild? row12112Orientation.signs box12112_26_gram562_run0 0 0 3 6 (8315320747142) false = box12112_26_gram562_left := by decide +kernel

private def box12112_26_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram562_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram562_right : Option (Grid 12) := box12112_26_gram562_rightRows.map Grid.ofRows
private theorem box12112_26_gram562_right_eq : splitChild? row12112Orientation.signs box12112_26_gram562_run0 0 0 3 6 (8315320747142) true = box12112_26_gram562_right := by decide +kernel

private def box12112_26_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram562_left.bind (run row12112Orientation.signs 5 0x76838673936286326032))).map Grid.toRows)
private def box12112_26_gram563_run0 : Option (Grid 12) := box12112_26_gram563_run0Rows.map Grid.ofRows
private theorem box12112_26_gram563_run0_eq : (box12112_26_gram562_left.bind (run row12112Orientation.signs 5 0x76838673936286326032)) = box12112_26_gram563_run0 := by decide +kernel

private theorem box12112_26_gram563_run : box12112_26_gram562_left.bind (run row12112Orientation.signs 5 0x76838673936286326032) = box12112_26_gram563_run0 :=
  box12112_26_gram563_run0_eq

private def box12112_26_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram563_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram563_left : Option (Grid 12) := box12112_26_gram563_leftRows.map Grid.ofRows
private theorem box12112_26_gram563_left_eq : splitChild? row12112Orientation.signs box12112_26_gram563_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram563_left := by decide +kernel

private def box12112_26_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram563_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram563_right : Option (Grid 12) := box12112_26_gram563_rightRows.map Grid.ofRows
private theorem box12112_26_gram563_right_eq : splitChild? row12112Orientation.signs box12112_26_gram563_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram563_right := by decide +kernel

private def box12112_26_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram563_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132))).map Grid.toRows)
private def box12112_26_gram564_run0 : Option (Grid 12) := box12112_26_gram564_run0Rows.map Grid.ofRows
private theorem box12112_26_gram564_run0_eq : (box12112_26_gram563_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132)) = box12112_26_gram564_run0 := by decide +kernel

private theorem box12112_26_gram564_run : box12112_26_gram563_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132) = box12112_26_gram564_run0 :=
  box12112_26_gram564_run0_eq

private def box12112_26_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram564_run0 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram564_left : Option (Grid 12) := box12112_26_gram564_leftRows.map Grid.ofRows
private theorem box12112_26_gram564_left_eq : splitChild? row12112Orientation.signs box12112_26_gram564_run0 0 0 2 3 (83259297829990) false = box12112_26_gram564_left := by decide +kernel

private def box12112_26_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram564_run0 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram564_right : Option (Grid 12) := box12112_26_gram564_rightRows.map Grid.ofRows
private theorem box12112_26_gram564_right_eq : splitChild? row12112Orientation.signs box12112_26_gram564_run0 0 0 2 3 (83259297829990) true = box12112_26_gram564_right := by decide +kernel

private def box12112_26_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram564_left.bind (run row12112Orientation.signs 24 0x631061988196918381638692936292719286728591837183816375218690728393629062813261325132603292712130))).map Grid.toRows)
private def box12112_26_gram565_run0 : Option (Grid 12) := box12112_26_gram565_run0Rows.map Grid.ofRows
private theorem box12112_26_gram565_run0_eq : (box12112_26_gram564_left.bind (run row12112Orientation.signs 24 0x631061988196918381638692936292719286728591837183816375218690728393629062813261325132603292712130)) = box12112_26_gram565_run0 := by decide +kernel

private theorem box12112_26_gram565_run : box12112_26_gram564_left.bind (run row12112Orientation.signs 24 0x631061988196918381638692936292719286728591837183816375218690728393629062813261325132603292712130) = box12112_26_gram565_run0 :=
  box12112_26_gram565_run0_eq

def box12112_26_gram565 : Tree 12 := .close 24 0x631061988196918381638692936292719286728591837183816375218690728393629062813261325132603292712130
private theorem box12112_26_gram565_checked : box12112_26_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram564_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram565_run (by decide +kernel)

private def box12112_26_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram564_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_26_gram566_run0 : Option (Grid 12) := box12112_26_gram566_run0Rows.map Grid.ofRows
private theorem box12112_26_gram566_run0_eq : (box12112_26_gram564_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_26_gram566_run0 := by decide +kernel

private theorem box12112_26_gram566_run : box12112_26_gram564_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_26_gram566_run0 :=
  box12112_26_gram566_run0_eq

def box12112_26_gram566 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_26_gram566_checked : box12112_26_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram564_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram566_run (by decide +kernel)

def box12112_26_gram564 : Tree 12 := .split 8 0x90717063903176837283918386328132 2 3 (83259297829990) box12112_26_gram565 box12112_26_gram566
private theorem box12112_26_gram564_checked : box12112_26_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram564_run box12112_26_gram564_left_eq box12112_26_gram564_right_eq box12112_26_gram565_checked box12112_26_gram566_checked

private theorem box12112_26_gram567_run : box12112_26_gram563_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram563_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram563_right

private def box12112_26_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram563_right 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram567_left : Option (Grid 12) := box12112_26_gram567_leftRows.map Grid.ofRows
private theorem box12112_26_gram567_left_eq : splitChild? row12112Orientation.signs box12112_26_gram563_right 0 0 2 3 (83259297829990) false = box12112_26_gram567_left := by decide +kernel

private def box12112_26_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram563_right 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram567_right : Option (Grid 12) := box12112_26_gram567_rightRows.map Grid.ofRows
private theorem box12112_26_gram567_right_eq : splitChild? row12112Orientation.signs box12112_26_gram563_right 0 0 2 3 (83259297829990) true = box12112_26_gram567_right := by decide +kernel

private def box12112_26_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram567_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263a982b37293629271a2519286b2635182b372b162863265328132713281308620a19472839183b2637263538293628132513280326032))).map Grid.toRows)
private def box12112_26_gram568_run0 : Option (Grid 12) := box12112_26_gram568_run0Rows.map Grid.ofRows
private theorem box12112_26_gram568_run0_eq : (box12112_26_gram567_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263a982b37293629271a2519286b2635182b372b162863265328132713281308620a19472839183b2637263538293628132513280326032)) = box12112_26_gram568_run0 := by decide +kernel

private def box12112_26_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram568_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_26_gram568_run32 : Option (Grid 12) := box12112_26_gram568_run32Rows.map Grid.ofRows
private theorem box12112_26_gram568_run32_eq : (box12112_26_gram568_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_26_gram568_run32 := by decide +kernel

private theorem box12112_26_gram568_run : box12112_26_gram567_left.bind (run row12112Orientation.signs 33 0x21b7b1a5a1949183b563b263a982b37293629271a2519286b2635182b372b162863265328132713281308620a19472839183b2637263538293628132513280326032) = box12112_26_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a5a1949183b563b263a982b37293629271a2519286b2635182b372b162863265328132713281308620a19472839183b2637263538293628132513280326032 box12112_26_gram568_run0_eq (box12112_26_gram568_run32_eq)

def box12112_26_gram568 : Tree 12 := .close 33 0x21b7b1a5a1949183b563b263a982b37293629271a2519286b2635182b372b162863265328132713281308620a19472839183b2637263538293628132513280326032
private theorem box12112_26_gram568_checked : box12112_26_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram568_run (by decide +kernel)

private def box12112_26_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram567_right.bind (run row12112Orientation.signs 32 0x948184618690619881969086918386929382908293629062813280329271928691837183816380638632869090717283918370639362906281326132603292712130))).map Grid.toRows)
private def box12112_26_gram569_run0 : Option (Grid 12) := box12112_26_gram569_run0Rows.map Grid.ofRows
private theorem box12112_26_gram569_run0_eq : (box12112_26_gram567_right.bind (run row12112Orientation.signs 32 0x948184618690619881969086918386929382908293629062813280329271928691837183816380638632869090717283918370639362906281326132603292712130)) = box12112_26_gram569_run0 := by decide +kernel

private def box12112_26_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram569_run0.bind (run row12112Orientation.signs 1 0x9481))).map Grid.toRows)
private def box12112_26_gram569_run32 : Option (Grid 12) := box12112_26_gram569_run32Rows.map Grid.ofRows
private theorem box12112_26_gram569_run32_eq : (box12112_26_gram569_run0.bind (run row12112Orientation.signs 1 0x9481)) = box12112_26_gram569_run32 := by decide +kernel

private theorem box12112_26_gram569_run : box12112_26_gram567_right.bind (run row12112Orientation.signs 33 0x948184618690619881969086918386929382908293629062813280329271928691837183816380638632869090717283918370639362906281326132603292712130) = box12112_26_gram569_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x948184618690619881969086918386929382908293629062813280329271928691837183816380638632869090717283918370639362906281326132603292712130 box12112_26_gram569_run0_eq (box12112_26_gram569_run32_eq)

def box12112_26_gram569 : Tree 12 := .close 33 0x948184618690619881969086918386929382908293629062813280329271928691837183816380638632869090717283918370639362906281326132603292712130
private theorem box12112_26_gram569_checked : box12112_26_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram569_run (by decide +kernel)

def box12112_26_gram567 : Tree 12 := .split 0 0x0 2 3 (83259297829990) box12112_26_gram568 box12112_26_gram569
private theorem box12112_26_gram567_checked : box12112_26_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram567_run box12112_26_gram567_left_eq box12112_26_gram567_right_eq box12112_26_gram568_checked box12112_26_gram569_checked

def box12112_26_gram563 : Tree 12 := .split 5 0x76838673936286326032 2 8 (-106910469005981) box12112_26_gram564 box12112_26_gram567
private theorem box12112_26_gram563_checked : box12112_26_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram563_run box12112_26_gram563_left_eq box12112_26_gram563_right_eq box12112_26_gram564_checked box12112_26_gram567_checked

private def box12112_26_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram562_right.bind (run row12112Orientation.signs 5 0x86737263936290626032))).map Grid.toRows)
private def box12112_26_gram570_run0 : Option (Grid 12) := box12112_26_gram570_run0Rows.map Grid.ofRows
private theorem box12112_26_gram570_run0_eq : (box12112_26_gram562_right.bind (run row12112Orientation.signs 5 0x86737263936290626032)) = box12112_26_gram570_run0 := by decide +kernel

private theorem box12112_26_gram570_run : box12112_26_gram562_right.bind (run row12112Orientation.signs 5 0x86737263936290626032) = box12112_26_gram570_run0 :=
  box12112_26_gram570_run0_eq

private def box12112_26_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram570_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram570_left : Option (Grid 12) := box12112_26_gram570_leftRows.map Grid.ofRows
private theorem box12112_26_gram570_left_eq : splitChild? row12112Orientation.signs box12112_26_gram570_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram570_left := by decide +kernel

private def box12112_26_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram570_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram570_right : Option (Grid 12) := box12112_26_gram570_rightRows.map Grid.ofRows
private theorem box12112_26_gram570_right_eq : splitChild? row12112Orientation.signs box12112_26_gram570_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram570_right := by decide +kernel

private def box12112_26_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram570_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132))).map Grid.toRows)
private def box12112_26_gram571_run0 : Option (Grid 12) := box12112_26_gram571_run0Rows.map Grid.ofRows
private theorem box12112_26_gram571_run0_eq : (box12112_26_gram570_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132)) = box12112_26_gram571_run0 := by decide +kernel

private theorem box12112_26_gram571_run : box12112_26_gram570_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132) = box12112_26_gram571_run0 :=
  box12112_26_gram571_run0_eq

private def box12112_26_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram571_run0 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram571_left : Option (Grid 12) := box12112_26_gram571_leftRows.map Grid.ofRows
private theorem box12112_26_gram571_left_eq : splitChild? row12112Orientation.signs box12112_26_gram571_run0 0 0 2 3 (83259297829990) false = box12112_26_gram571_left := by decide +kernel

private def box12112_26_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram571_run0 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram571_right : Option (Grid 12) := box12112_26_gram571_rightRows.map Grid.ofRows
private theorem box12112_26_gram571_right_eq : splitChild? row12112Orientation.signs box12112_26_gram571_run0 0 0 2 3 (83259297829990) true = box12112_26_gram571_right := by decide +kernel

private def box12112_26_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram571_left.bind (run row12112Orientation.signs 32 0x9164649164816480918381638063936284919271869092869183718381639362906286909286806390718690718381638063706376329071869072839183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_26_gram572_run0 : Option (Grid 12) := box12112_26_gram572_run0Rows.map Grid.ofRows
private theorem box12112_26_gram572_run0_eq : (box12112_26_gram571_left.bind (run row12112Orientation.signs 32 0x9164649164816480918381638063936284919271869092869183718381639362906286909286806390718690718381638063706376329071869072839183718370639362906281528632813261325132603292712130)) = box12112_26_gram572_run0 := by decide +kernel

private def box12112_26_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram572_run0.bind (run row12112Orientation.signs 11 0x91646491648164809183816380639362849192718690))).map Grid.toRows)
private def box12112_26_gram572_run32 : Option (Grid 12) := box12112_26_gram572_run32Rows.map Grid.ofRows
private theorem box12112_26_gram572_run32_eq : (box12112_26_gram572_run0.bind (run row12112Orientation.signs 11 0x91646491648164809183816380639362849192718690)) = box12112_26_gram572_run32 := by decide +kernel

private theorem box12112_26_gram572_run : box12112_26_gram571_left.bind (run row12112Orientation.signs 43 0x9164649164816480918381638063936284919271869092869183718381639362906286909286806390718690718381638063706376329071869072839183718370639362906281528632813261325132603292712130) = box12112_26_gram572_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x9164649164816480918381638063936284919271869092869183718381639362906286909286806390718690718381638063706376329071869072839183718370639362906281528632813261325132603292712130 box12112_26_gram572_run0_eq (box12112_26_gram572_run32_eq)

def box12112_26_gram572 : Tree 12 := .close 43 0x9164649164816480918381638063936284919271869092869183718381639362906286909286806390718690718381638063706376329071869072839183718370639362906281528632813261325132603292712130
private theorem box12112_26_gram572_checked : box12112_26_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram571_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram572_run (by decide +kernel)

private def box12112_26_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram571_right.bind (run row12112Orientation.signs 14 0x31988196819391839382936292718690928686328132613260322130))).map Grid.toRows)
private def box12112_26_gram573_run0 : Option (Grid 12) := box12112_26_gram573_run0Rows.map Grid.ofRows
private theorem box12112_26_gram573_run0_eq : (box12112_26_gram571_right.bind (run row12112Orientation.signs 14 0x31988196819391839382936292718690928686328132613260322130)) = box12112_26_gram573_run0 := by decide +kernel

private theorem box12112_26_gram573_run : box12112_26_gram571_right.bind (run row12112Orientation.signs 14 0x31988196819391839382936292718690928686328132613260322130) = box12112_26_gram573_run0 :=
  box12112_26_gram573_run0_eq

def box12112_26_gram573 : Tree 12 := .close 14 0x31988196819391839382936292718690928686328132613260322130
private theorem box12112_26_gram573_checked : box12112_26_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram573_run (by decide +kernel)

def box12112_26_gram571 : Tree 12 := .split 7 0x9071706376837283918386328132 2 3 (83259297829990) box12112_26_gram572 box12112_26_gram573
private theorem box12112_26_gram571_checked : box12112_26_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram571_run box12112_26_gram571_left_eq box12112_26_gram571_right_eq box12112_26_gram572_checked box12112_26_gram573_checked

private theorem box12112_26_gram574_run : box12112_26_gram570_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram570_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram570_right

private def box12112_26_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram570_right 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram574_left : Option (Grid 12) := box12112_26_gram574_leftRows.map Grid.ofRows
private theorem box12112_26_gram574_left_eq : splitChild? row12112Orientation.signs box12112_26_gram570_right 0 0 2 3 (83259297829990) false = box12112_26_gram574_left := by decide +kernel

private def box12112_26_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram570_right 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram574_right : Option (Grid 12) := box12112_26_gram574_rightRows.map Grid.ofRows
private theorem box12112_26_gram574_right_eq : splitChild? row12112Orientation.signs box12112_26_gram570_right 0 0 2 3 (83259297829990) true = box12112_26_gram574_right := by decide +kernel

private def box12112_26_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram574_left.bind (run row12112Orientation.signs 32 0x8641843143212130321021b7b1a54285a1949183b563b263b372936243819271546142515496b26395825182b3728632653281327132513292718130862072839183b263b163538281326132803260322130))).map Grid.toRows)
private def box12112_26_gram575_run0 : Option (Grid 12) := box12112_26_gram575_run0Rows.map Grid.ofRows
private theorem box12112_26_gram575_run0_eq : (box12112_26_gram574_left.bind (run row12112Orientation.signs 32 0x8641843143212130321021b7b1a54285a1949183b563b263b372936243819271546142515496b26395825182b3728632653281327132513292718130862072839183b263b163538281326132803260322130)) = box12112_26_gram575_run0 := by decide +kernel

private def box12112_26_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram575_run0.bind (run row12112Orientation.signs 9 0x8641843143212130321021b7b1a54285a194))).map Grid.toRows)
private def box12112_26_gram575_run32 : Option (Grid 12) := box12112_26_gram575_run32Rows.map Grid.ofRows
private theorem box12112_26_gram575_run32_eq : (box12112_26_gram575_run0.bind (run row12112Orientation.signs 9 0x8641843143212130321021b7b1a54285a194)) = box12112_26_gram575_run32 := by decide +kernel

private theorem box12112_26_gram575_run : box12112_26_gram574_left.bind (run row12112Orientation.signs 41 0x8641843143212130321021b7b1a54285a1949183b563b263b372936243819271546142515496b26395825182b3728632653281327132513292718130862072839183b263b163538281326132803260322130) = box12112_26_gram575_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x8641843143212130321021b7b1a54285a1949183b563b263b372936243819271546142515496b26395825182b3728632653281327132513292718130862072839183b263b163538281326132803260322130 box12112_26_gram575_run0_eq (box12112_26_gram575_run32_eq)

def box12112_26_gram575 : Tree 12 := .close 41 0x8641843143212130321021b7b1a54285a1949183b563b263b372936243819271546142515496b26395825182b3728632653281327132513292718130862072839183b263b163538281326132803260322130
private theorem box12112_26_gram575_checked : box12112_26_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram574_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram575_run (by decide +kernel)

private def box12112_26_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram574_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632927186909071706376839183906286328132613260322130))).map Grid.toRows)
private def box12112_26_gram576_run0 : Option (Grid 12) := box12112_26_gram576_run0Rows.map Grid.ofRows
private theorem box12112_26_gram576_run0_eq : (box12112_26_gram574_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632927186909071706376839183906286328132613260322130)) = box12112_26_gram576_run0 := by decide +kernel

private theorem box12112_26_gram576_run : box12112_26_gram574_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632927186909071706376839183906286328132613260322130) = box12112_26_gram576_run0 :=
  box12112_26_gram576_run0_eq

def box12112_26_gram576 : Tree 12 := .close 22 0x6194648164808491918393628132928681638632927186909071706376839183906286328132613260322130
private theorem box12112_26_gram576_checked : box12112_26_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram576_run (by decide +kernel)

def box12112_26_gram574 : Tree 12 := .split 0 0x0 2 3 (83259297829990) box12112_26_gram575 box12112_26_gram576
private theorem box12112_26_gram574_checked : box12112_26_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram574_run box12112_26_gram574_left_eq box12112_26_gram574_right_eq box12112_26_gram575_checked box12112_26_gram576_checked

def box12112_26_gram570 : Tree 12 := .split 5 0x86737263936290626032 2 8 (-106910469005981) box12112_26_gram571 box12112_26_gram574
private theorem box12112_26_gram570_checked : box12112_26_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram570_run box12112_26_gram570_left_eq box12112_26_gram570_right_eq box12112_26_gram571_checked box12112_26_gram574_checked

def box12112_26_gram562 : Tree 12 := .split 4 0x9271728372302130 3 6 (8315320747142) box12112_26_gram563 box12112_26_gram570
private theorem box12112_26_gram562_checked : box12112_26_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram548_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram562_run box12112_26_gram562_left_eq box12112_26_gram562_right_eq box12112_26_gram563_checked box12112_26_gram570_checked

def box12112_26_gram548 : Tree 12 := .split 0 0x0 2 3 (75319725583181) box12112_26_gram549 box12112_26_gram562
private theorem box12112_26_gram548_checked : box12112_26_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram548_run box12112_26_gram548_left_eq box12112_26_gram548_right_eq box12112_26_gram549_checked box12112_26_gram562_checked

private def box12112_26_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram547_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram577_run0 : Option (Grid 12) := box12112_26_gram577_run0Rows.map Grid.ofRows
private theorem box12112_26_gram577_run0_eq : (box12112_26_gram547_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram577_run0 := by decide +kernel

private theorem box12112_26_gram577_run : box12112_26_gram547_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram577_run0 :=
  box12112_26_gram577_run0_eq

private def box12112_26_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram577_run0 0 0 2 3 (75319725583181) false).map Grid.toRows)
private def box12112_26_gram577_left : Option (Grid 12) := box12112_26_gram577_leftRows.map Grid.ofRows
private theorem box12112_26_gram577_left_eq : splitChild? row12112Orientation.signs box12112_26_gram577_run0 0 0 2 3 (75319725583181) false = box12112_26_gram577_left := by decide +kernel

private def box12112_26_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram577_run0 0 0 2 3 (75319725583181) true).map Grid.toRows)
private def box12112_26_gram577_right : Option (Grid 12) := box12112_26_gram577_rightRows.map Grid.ofRows
private theorem box12112_26_gram577_right_eq : splitChild? row12112Orientation.signs box12112_26_gram577_run0 0 0 2 3 (75319725583181) true = box12112_26_gram577_right := by decide +kernel

private def box12112_26_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram577_left.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104210408140318465806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b3726532b263b37286327283b26372638163538286526532813261322130))).map Grid.toRows)
private def box12112_26_gram578_run0 : Option (Grid 12) := box12112_26_gram578_run0Rows.map Grid.ofRows
private theorem box12112_26_gram578_run0_eq : (box12112_26_gram577_left.bind (run row12112Orientation.signs 32 0x643242818461864184314321648043104210408140318465806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b3726532b263b37286327283b26372638163538286526532813261322130)) = box12112_26_gram578_run0 := by decide +kernel

private def box12112_26_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram578_run0.bind (run row12112Orientation.signs 12 0x643242818461864184314321648043104210408140318465))).map Grid.toRows)
private def box12112_26_gram578_run32 : Option (Grid 12) := box12112_26_gram578_run32Rows.map Grid.ofRows
private theorem box12112_26_gram578_run32_eq : (box12112_26_gram578_run0.bind (run row12112Orientation.signs 12 0x643242818461864184314321648043104210408140318465)) = box12112_26_gram578_run32 := by decide +kernel

private theorem box12112_26_gram578_run : box12112_26_gram577_left.bind (run row12112Orientation.signs 44 0x643242818461864184314321648043104210408140318465806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b3726532b263b37286327283b26372638163538286526532813261322130) = box12112_26_gram578_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x643242818461864184314321648043104210408140318465806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b3726532b263b37286327283b26372638163538286526532813261322130 box12112_26_gram578_run0_eq (box12112_26_gram578_run32_eq)

def box12112_26_gram578 : Tree 12 := .close 44 0x643242818461864184314321648043104210408140318465806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b3726532b263b37286327283b26372638163538286526532813261322130
private theorem box12112_26_gram578_checked : box12112_26_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram577_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram578_run (by decide +kernel)

private def box12112_26_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram577_right.bind (run row12112Orientation.signs 12 0x867376327283728181328152513242105382b16272302130))).map Grid.toRows)
private def box12112_26_gram579_run0 : Option (Grid 12) := box12112_26_gram579_run0Rows.map Grid.ofRows
private theorem box12112_26_gram579_run0_eq : (box12112_26_gram577_right.bind (run row12112Orientation.signs 12 0x867376327283728181328152513242105382b16272302130)) = box12112_26_gram579_run0 := by decide +kernel

private theorem box12112_26_gram579_run : box12112_26_gram577_right.bind (run row12112Orientation.signs 12 0x867376327283728181328152513242105382b16272302130) = box12112_26_gram579_run0 :=
  box12112_26_gram579_run0_eq

private def box12112_26_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram579_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram579_left : Option (Grid 12) := box12112_26_gram579_leftRows.map Grid.ofRows
private theorem box12112_26_gram579_left_eq : splitChild? row12112Orientation.signs box12112_26_gram579_run0 0 0 3 6 (8315320747142) false = box12112_26_gram579_left := by decide +kernel

private def box12112_26_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram579_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram579_right : Option (Grid 12) := box12112_26_gram579_rightRows.map Grid.ofRows
private theorem box12112_26_gram579_right_eq : splitChild? row12112Orientation.signs box12112_26_gram579_run0 0 0 3 6 (8315320747142) true = box12112_26_gram579_right := by decide +kernel

private def box12112_26_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram579_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_26_gram580_run0 : Option (Grid 12) := box12112_26_gram580_run0Rows.map Grid.ofRows
private theorem box12112_26_gram580_run0_eq : (box12112_26_gram579_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_26_gram580_run0 := by decide +kernel

private theorem box12112_26_gram580_run : box12112_26_gram579_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_26_gram580_run0 :=
  box12112_26_gram580_run0_eq

private def box12112_26_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram580_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram580_left : Option (Grid 12) := box12112_26_gram580_leftRows.map Grid.ofRows
private theorem box12112_26_gram580_left_eq : splitChild? row12112Orientation.signs box12112_26_gram580_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram580_left := by decide +kernel

private def box12112_26_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram580_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram580_right : Option (Grid 12) := box12112_26_gram580_rightRows.map Grid.ofRows
private theorem box12112_26_gram580_right_eq : splitChild? row12112Orientation.signs box12112_26_gram580_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram580_right := by decide +kernel

private theorem box12112_26_gram581_run : box12112_26_gram580_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram580_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram580_left

private def box12112_26_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram580_left 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram581_left : Option (Grid 12) := box12112_26_gram581_leftRows.map Grid.ofRows
private theorem box12112_26_gram581_left_eq : splitChild? row12112Orientation.signs box12112_26_gram580_left 0 0 2 3 (83259297829990) false = box12112_26_gram581_left := by decide +kernel

private def box12112_26_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram580_left 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram581_right : Option (Grid 12) := box12112_26_gram581_rightRows.map Grid.ofRows
private theorem box12112_26_gram581_right_eq : splitChild? row12112Orientation.signs box12112_26_gram580_left 0 0 2 3 (83259297829990) true = box12112_26_gram581_right := by decide +kernel

private def box12112_26_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram581_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130))).map Grid.toRows)
private def box12112_26_gram582_run0 : Option (Grid 12) := box12112_26_gram582_run0Rows.map Grid.ofRows
private theorem box12112_26_gram582_run0_eq : (box12112_26_gram581_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130)) = box12112_26_gram582_run0 := by decide +kernel

private theorem box12112_26_gram582_run : box12112_26_gram581_left.bind (run row12112Orientation.signs 14 0x91848453438184615461658253829182518286328132613251322130) = box12112_26_gram582_run0 :=
  box12112_26_gram582_run0_eq

def box12112_26_gram582 : Tree 12 := .close 14 0x91848453438184615461658253829182518286328132613251322130
private theorem box12112_26_gram582_checked : box12112_26_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram581_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram582_run (by decide +kernel)

private def box12112_26_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram581_right.bind (run row12112Orientation.signs 17 0x86418431432143104210428554614031431065825182863281326132513240212130))).map Grid.toRows)
private def box12112_26_gram583_run0 : Option (Grid 12) := box12112_26_gram583_run0Rows.map Grid.ofRows
private theorem box12112_26_gram583_run0_eq : (box12112_26_gram581_right.bind (run row12112Orientation.signs 17 0x86418431432143104210428554614031431065825182863281326132513240212130)) = box12112_26_gram583_run0 := by decide +kernel

private theorem box12112_26_gram583_run : box12112_26_gram581_right.bind (run row12112Orientation.signs 17 0x86418431432143104210428554614031431065825182863281326132513240212130) = box12112_26_gram583_run0 :=
  box12112_26_gram583_run0_eq

def box12112_26_gram583 : Tree 12 := .close 17 0x86418431432143104210428554614031431065825182863281326132513240212130
private theorem box12112_26_gram583_checked : box12112_26_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram581_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram583_run (by decide +kernel)

def box12112_26_gram581 : Tree 12 := .split 0 0x0 2 3 (83259297829990) box12112_26_gram582 box12112_26_gram583
private theorem box12112_26_gram581_checked : box12112_26_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram580_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram581_run box12112_26_gram581_left_eq box12112_26_gram581_right_eq box12112_26_gram582_checked box12112_26_gram583_checked

private def box12112_26_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram580_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_26_gram584_run0 : Option (Grid 12) := box12112_26_gram584_run0Rows.map Grid.ofRows
private theorem box12112_26_gram584_run0_eq : (box12112_26_gram580_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_26_gram584_run0 := by decide +kernel

private theorem box12112_26_gram584_run : box12112_26_gram580_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_26_gram584_run0 :=
  box12112_26_gram584_run0_eq

def box12112_26_gram584 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_26_gram584_checked : box12112_26_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram584_run (by decide +kernel)

def box12112_26_gram580 : Tree 12 := .split 1 0x6132 2 8 (-84273847033509) box12112_26_gram581 box12112_26_gram584
private theorem box12112_26_gram580_checked : box12112_26_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram580_run box12112_26_gram580_left_eq box12112_26_gram580_right_eq box12112_26_gram581_checked box12112_26_gram584_checked

private def box12112_26_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram579_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_26_gram585_run0 : Option (Grid 12) := box12112_26_gram585_run0Rows.map Grid.ofRows
private theorem box12112_26_gram585_run0_eq : (box12112_26_gram579_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_26_gram585_run0 := by decide +kernel

private theorem box12112_26_gram585_run : box12112_26_gram579_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_26_gram585_run0 :=
  box12112_26_gram585_run0_eq

private def box12112_26_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram585_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram585_left : Option (Grid 12) := box12112_26_gram585_leftRows.map Grid.ofRows
private theorem box12112_26_gram585_left_eq : splitChild? row12112Orientation.signs box12112_26_gram585_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram585_left := by decide +kernel

private def box12112_26_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram585_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram585_right : Option (Grid 12) := box12112_26_gram585_rightRows.map Grid.ofRows
private theorem box12112_26_gram585_right_eq : splitChild? row12112Orientation.signs box12112_26_gram585_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram585_right := by decide +kernel

private def box12112_26_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram585_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582))).map Grid.toRows)
private def box12112_26_gram586_run0 : Option (Grid 12) := box12112_26_gram586_run0Rows.map Grid.ofRows
private theorem box12112_26_gram586_run0_eq : (box12112_26_gram585_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582)) = box12112_26_gram586_run0 := by decide +kernel

private theorem box12112_26_gram586_run : box12112_26_gram585_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727283b2636582) = box12112_26_gram586_run0 :=
  box12112_26_gram586_run0_eq

private def box12112_26_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram586_run0 0 0 2 3 (83259297829990) false).map Grid.toRows)
private def box12112_26_gram586_left : Option (Grid 12) := box12112_26_gram586_leftRows.map Grid.ofRows
private theorem box12112_26_gram586_left_eq : splitChild? row12112Orientation.signs box12112_26_gram586_run0 0 0 2 3 (83259297829990) false = box12112_26_gram586_left := by decide +kernel

private def box12112_26_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram586_run0 0 0 2 3 (83259297829990) true).map Grid.toRows)
private def box12112_26_gram586_right : Option (Grid 12) := box12112_26_gram586_rightRows.map Grid.ofRows
private theorem box12112_26_gram586_right_eq : splitChild? row12112Orientation.signs box12112_26_gram586_run0 0 0 2 3 (83259297829990) true = box12112_26_gram586_right := by decide +kernel

private def box12112_26_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram586_left.bind (run row12112Orientation.signs 25 0x845242b184615461425154969586b1a5a194b563b2636582538291825182b372b17286326532b13281327132613251322130))).map Grid.toRows)
private def box12112_26_gram587_run0 : Option (Grid 12) := box12112_26_gram587_run0Rows.map Grid.ofRows
private theorem box12112_26_gram587_run0_eq : (box12112_26_gram586_left.bind (run row12112Orientation.signs 25 0x845242b184615461425154969586b1a5a194b563b2636582538291825182b372b17286326532b13281327132613251322130)) = box12112_26_gram587_run0 := by decide +kernel

private theorem box12112_26_gram587_run : box12112_26_gram586_left.bind (run row12112Orientation.signs 25 0x845242b184615461425154969586b1a5a194b563b2636582538291825182b372b17286326532b13281327132613251322130) = box12112_26_gram587_run0 :=
  box12112_26_gram587_run0_eq

def box12112_26_gram587 : Tree 12 := .close 25 0x845242b184615461425154969586b1a5a194b563b2636582538291825182b372b17286326532b13281327132613251322130
private theorem box12112_26_gram587_checked : box12112_26_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram586_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram587_run (by decide +kernel)

private def box12112_26_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram586_right.bind (run row12112Orientation.signs 14 0x91848453438184615461431053829182518281326132513240212130))).map Grid.toRows)
private def box12112_26_gram588_run0 : Option (Grid 12) := box12112_26_gram588_run0Rows.map Grid.ofRows
private theorem box12112_26_gram588_run0_eq : (box12112_26_gram586_right.bind (run row12112Orientation.signs 14 0x91848453438184615461431053829182518281326132513240212130)) = box12112_26_gram588_run0 := by decide +kernel

private theorem box12112_26_gram588_run : box12112_26_gram586_right.bind (run row12112Orientation.signs 14 0x91848453438184615461431053829182518281326132513240212130) = box12112_26_gram588_run0 :=
  box12112_26_gram588_run0_eq

def box12112_26_gram588 : Tree 12 := .close 14 0x91848453438184615461431053829182518281326132513240212130
private theorem box12112_26_gram588_checked : box12112_26_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram586_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram588_run (by decide +kernel)

def box12112_26_gram586 : Tree 12 := .split 9 0xb263b372b263b372b263b3727283b2636582 2 3 (83259297829990) box12112_26_gram587 box12112_26_gram588
private theorem box12112_26_gram586_checked : box12112_26_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram585_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram586_run box12112_26_gram586_left_eq box12112_26_gram586_right_eq box12112_26_gram587_checked box12112_26_gram588_checked

private def box12112_26_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram585_right.bind (run row12112Orientation.signs 10 0x6194918464834381842142859182618286328132))).map Grid.toRows)
private def box12112_26_gram589_run0 : Option (Grid 12) := box12112_26_gram589_run0Rows.map Grid.ofRows
private theorem box12112_26_gram589_run0_eq : (box12112_26_gram585_right.bind (run row12112Orientation.signs 10 0x6194918464834381842142859182618286328132)) = box12112_26_gram589_run0 := by decide +kernel

private theorem box12112_26_gram589_run : box12112_26_gram585_right.bind (run row12112Orientation.signs 10 0x6194918464834381842142859182618286328132) = box12112_26_gram589_run0 :=
  box12112_26_gram589_run0_eq

def box12112_26_gram589 : Tree 12 := .close 10 0x6194918464834381842142859182618286328132
private theorem box12112_26_gram589_checked : box12112_26_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram589_run (by decide +kernel)

def box12112_26_gram585 : Tree 12 := .split 1 0x8632 2 8 (-84273847033509) box12112_26_gram586 box12112_26_gram589
private theorem box12112_26_gram585_checked : box12112_26_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram585_run box12112_26_gram585_left_eq box12112_26_gram585_right_eq box12112_26_gram586_checked box12112_26_gram589_checked

def box12112_26_gram579 : Tree 12 := .split 12 0x867376327283728181328152513242105382b16272302130 3 6 (8315320747142) box12112_26_gram580 box12112_26_gram585
private theorem box12112_26_gram579_checked : box12112_26_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram579_run box12112_26_gram579_left_eq box12112_26_gram579_right_eq box12112_26_gram580_checked box12112_26_gram585_checked

def box12112_26_gram577 : Tree 12 := .split 1 0x4285 2 3 (75319725583181) box12112_26_gram578 box12112_26_gram579
private theorem box12112_26_gram577_checked : box12112_26_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram577_run box12112_26_gram577_left_eq box12112_26_gram577_right_eq box12112_26_gram578_checked box12112_26_gram579_checked

def box12112_26_gram547 : Tree 12 := .split 3 0x512050636532 2 8 (-95592158019745) box12112_26_gram548 box12112_26_gram577
theorem box12112_26_gram547_checked : box12112_26_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram547_run box12112_26_gram547_left_eq box12112_26_gram547_right_eq box12112_26_gram548_checked box12112_26_gram577_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
