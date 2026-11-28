module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram497_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_27_gram545_run0 : Option (Grid 12) := box12112_27_gram545_run0Rows.map Grid.ofRows
private theorem box12112_27_gram545_run0_eq : (box12112_27_gram497_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_27_gram545_run0 := by decide +kernel

private theorem box12112_27_gram545_run : box12112_27_gram497_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_27_gram545_run0 :=
  box12112_27_gram545_run0_eq

private def box12112_27_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram545_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram545_left : Option (Grid 12) := box12112_27_gram545_leftRows.map Grid.ofRows
private theorem box12112_27_gram545_left_eq : splitChild? row12112Orientation.signs box12112_27_gram545_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram545_left := by decide +kernel

private def box12112_27_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram545_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram545_right : Option (Grid 12) := box12112_27_gram545_rightRows.map Grid.ofRows
private theorem box12112_27_gram545_right_eq : splitChild? row12112Orientation.signs box12112_27_gram545_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram545_right := by decide +kernel

private theorem box12112_27_gram546_run : box12112_27_gram545_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram545_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram545_left

private def box12112_27_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram545_left 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram546_left : Option (Grid 12) := box12112_27_gram546_leftRows.map Grid.ofRows
private theorem box12112_27_gram546_left_eq : splitChild? row12112Orientation.signs box12112_27_gram545_left 0 0 2 3 (75764852448665) false = box12112_27_gram546_left := by decide +kernel

private def box12112_27_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram545_left 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram546_right : Option (Grid 12) := box12112_27_gram546_rightRows.map Grid.ofRows
private theorem box12112_27_gram546_right_eq : splitChild? row12112Orientation.signs box12112_27_gram545_left 0 0 2 3 (75764852448665) true = box12112_27_gram546_right := by decide +kernel

private def box12112_27_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram546_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_27_gram547_run0 : Option (Grid 12) := box12112_27_gram547_run0Rows.map Grid.ofRows
private theorem box12112_27_gram547_run0_eq : (box12112_27_gram546_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram547_run0 := by decide +kernel

private theorem box12112_27_gram547_run : box12112_27_gram546_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram547_run0 :=
  box12112_27_gram547_run0_eq

private def box12112_27_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram547_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram547_left : Option (Grid 12) := box12112_27_gram547_leftRows.map Grid.ofRows
private theorem box12112_27_gram547_left_eq : splitChild? row12112Orientation.signs box12112_27_gram547_run0 0 0 3 6 (8754010218727) false = box12112_27_gram547_left := by decide +kernel

private def box12112_27_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram547_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram547_right : Option (Grid 12) := box12112_27_gram547_rightRows.map Grid.ofRows
private theorem box12112_27_gram547_right_eq : splitChild? row12112Orientation.signs box12112_27_gram547_run0 0 0 3 6 (8754010218727) true = box12112_27_gram547_right := by decide +kernel

private def box12112_27_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram547_left.bind (run row12112Orientation.signs 2 0x7263b162))).map Grid.toRows)
private def box12112_27_gram548_run0 : Option (Grid 12) := box12112_27_gram548_run0Rows.map Grid.ofRows
private theorem box12112_27_gram548_run0_eq : (box12112_27_gram547_left.bind (run row12112Orientation.signs 2 0x7263b162)) = box12112_27_gram548_run0 := by decide +kernel

private theorem box12112_27_gram548_run : box12112_27_gram547_left.bind (run row12112Orientation.signs 2 0x7263b162) = box12112_27_gram548_run0 :=
  box12112_27_gram548_run0_eq

private def box12112_27_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram548_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram548_left : Option (Grid 12) := box12112_27_gram548_leftRows.map Grid.ofRows
private theorem box12112_27_gram548_left_eq : splitChild? row12112Orientation.signs box12112_27_gram548_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram548_left := by decide +kernel

private def box12112_27_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram548_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram548_right : Option (Grid 12) := box12112_27_gram548_rightRows.map Grid.ofRows
private theorem box12112_27_gram548_right_eq : splitChild? row12112Orientation.signs box12112_27_gram548_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram548_right := by decide +kernel

private def box12112_27_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram548_left.bind (run row12112Orientation.signs 13 0xb263b372b2767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_27_gram549_run0 : Option (Grid 12) := box12112_27_gram549_run0Rows.map Grid.ofRows
private theorem box12112_27_gram549_run0_eq : (box12112_27_gram548_left.bind (run row12112Orientation.signs 13 0xb263b372b2767683728372638632768386528152653251325382)) = box12112_27_gram549_run0 := by decide +kernel

private theorem box12112_27_gram549_run : box12112_27_gram548_left.bind (run row12112Orientation.signs 13 0xb263b372b2767683728372638632768386528152653251325382) = box12112_27_gram549_run0 :=
  box12112_27_gram549_run0_eq

private def box12112_27_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram549_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram549_left : Option (Grid 12) := box12112_27_gram549_leftRows.map Grid.ofRows
private theorem box12112_27_gram549_left_eq : splitChild? row12112Orientation.signs box12112_27_gram549_run0 0 0 2 3 (67842391163588) false = box12112_27_gram549_left := by decide +kernel

private def box12112_27_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram549_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram549_right : Option (Grid 12) := box12112_27_gram549_rightRows.map Grid.ofRows
private theorem box12112_27_gram549_right_eq : splitChild? row12112Orientation.signs box12112_27_gram549_run0 0 0 2 3 (67842391163588) true = box12112_27_gram549_right := by decide +kernel

private def box12112_27_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram549_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829182b37281322130))).map Grid.toRows)
private def box12112_27_gram550_run0 : Option (Grid 12) := box12112_27_gram550_run0Rows.map Grid.ofRows
private theorem box12112_27_gram550_run0_eq : (box12112_27_gram549_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829182b37281322130)) = box12112_27_gram550_run0 := by decide +kernel

private theorem box12112_27_gram550_run : box12112_27_gram549_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829182b37281322130) = box12112_27_gram550_run0 :=
  box12112_27_gram550_run0_eq

def box12112_27_gram550 : Tree 12 := .close 16 0x21b7b1a5b563b263b372653271325132a1947283b26353829182b37281322130
private theorem box12112_27_gram550_checked : box12112_27_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram550_run (by decide +kernel)

private def box12112_27_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram549_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130))).map Grid.toRows)
private def box12112_27_gram551_run0 : Option (Grid 12) := box12112_27_gram551_run0Rows.map Grid.ofRows
private theorem box12112_27_gram551_run0_eq : (box12112_27_gram549_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130)) = box12112_27_gram551_run0 := by decide +kernel

private theorem box12112_27_gram551_run : box12112_27_gram549_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130) = box12112_27_gram551_run0 :=
  box12112_27_gram551_run0_eq

def box12112_27_gram551 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472839183b26353825182b372936286328132513292712130
private theorem box12112_27_gram551_checked : box12112_27_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram551_run (by decide +kernel)

def box12112_27_gram549 : Tree 12 := .split 13 0xb263b372b2767683728372638632768386528152653251325382 2 3 (67842391163588) box12112_27_gram550 box12112_27_gram551
private theorem box12112_27_gram549_checked : box12112_27_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram548_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram549_run box12112_27_gram549_left_eq box12112_27_gram549_right_eq box12112_27_gram550_checked box12112_27_gram551_checked

private def box12112_27_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram548_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b263b372b263653272835382))).map Grid.toRows)
private def box12112_27_gram552_run0 : Option (Grid 12) := box12112_27_gram552_run0Rows.map Grid.ofRows
private theorem box12112_27_gram552_run0_eq : (box12112_27_gram548_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b263b372b263653272835382)) = box12112_27_gram552_run0 := by decide +kernel

private theorem box12112_27_gram552_run : box12112_27_gram548_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b263b372b263653272835382) = box12112_27_gram552_run0 :=
  box12112_27_gram552_run0_eq

private def box12112_27_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram552_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram552_left : Option (Grid 12) := box12112_27_gram552_leftRows.map Grid.ofRows
private theorem box12112_27_gram552_left_eq : splitChild? row12112Orientation.signs box12112_27_gram552_run0 0 0 2 3 (67842391163588) false = box12112_27_gram552_left := by decide +kernel

private def box12112_27_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram552_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram552_right : Option (Grid 12) := box12112_27_gram552_rightRows.map Grid.ofRows
private theorem box12112_27_gram552_right_eq : splitChild? row12112Orientation.signs box12112_27_gram552_run0 0 0 2 3 (67842391163588) true = box12112_27_gram552_right := by decide +kernel

private def box12112_27_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram552_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_27_gram553_run0 : Option (Grid 12) := box12112_27_gram553_run0Rows.map Grid.ofRows
private theorem box12112_27_gram553_run0_eq : (box12112_27_gram552_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130)) = box12112_27_gram553_run0 := by decide +kernel

private theorem box12112_27_gram553_run : box12112_27_gram552_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130) = box12112_27_gram553_run0 :=
  box12112_27_gram553_run0_eq

def box12112_27_gram553 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130
private theorem box12112_27_gram553_checked : box12112_27_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram552_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram553_run (by decide +kernel)

private def box12112_27_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram552_right.bind (run row12112Orientation.signs 17 0x81528132825151bab1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_27_gram554_run0 : Option (Grid 12) := box12112_27_gram554_run0Rows.map Grid.ofRows
private theorem box12112_27_gram554_run0_eq : (box12112_27_gram552_right.bind (run row12112Orientation.signs 17 0x81528132825151bab1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_27_gram554_run0 := by decide +kernel

private theorem box12112_27_gram554_run : box12112_27_gram552_right.bind (run row12112Orientation.signs 17 0x81528132825151bab1a5a194b563538291825182b372a1526532b132813251322130) = box12112_27_gram554_run0 :=
  box12112_27_gram554_run0_eq

def box12112_27_gram554 : Tree 12 := .close 17 0x81528132825151bab1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_27_gram554_checked : box12112_27_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram552_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram554_run (by decide +kernel)

def box12112_27_gram552 : Tree 12 := .split 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b263b372b263653272835382 2 3 (67842391163588) box12112_27_gram553 box12112_27_gram554
private theorem box12112_27_gram552_checked : box12112_27_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram548_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram552_run box12112_27_gram552_left_eq box12112_27_gram552_right_eq box12112_27_gram553_checked box12112_27_gram554_checked

def box12112_27_gram548 : Tree 12 := .split 2 0x7263b162 2 8 (-107299416468304) box12112_27_gram549 box12112_27_gram552
private theorem box12112_27_gram548_checked : box12112_27_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram547_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram548_run box12112_27_gram548_left_eq box12112_27_gram548_right_eq box12112_27_gram549_checked box12112_27_gram552_checked

private def box12112_27_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram547_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132))).map Grid.toRows)
private def box12112_27_gram555_run0 : Option (Grid 12) := box12112_27_gram555_run0Rows.map Grid.ofRows
private theorem box12112_27_gram555_run0_eq : (box12112_27_gram547_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132)) = box12112_27_gram555_run0 := by decide +kernel

private theorem box12112_27_gram555_run : box12112_27_gram547_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132) = box12112_27_gram555_run0 :=
  box12112_27_gram555_run0_eq

private def box12112_27_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram555_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram555_left : Option (Grid 12) := box12112_27_gram555_leftRows.map Grid.ofRows
private theorem box12112_27_gram555_left_eq : splitChild? row12112Orientation.signs box12112_27_gram555_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram555_left := by decide +kernel

private def box12112_27_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram555_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram555_right : Option (Grid 12) := box12112_27_gram555_rightRows.map Grid.ofRows
private theorem box12112_27_gram555_right_eq : splitChild? row12112Orientation.signs box12112_27_gram555_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram555_right := by decide +kernel

private def box12112_27_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram555_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b2639182813271329271b376768372837263816386327683865265325382))).map Grid.toRows)
private def box12112_27_gram556_run0 : Option (Grid 12) := box12112_27_gram556_run0Rows.map Grid.ofRows
private theorem box12112_27_gram556_run0_eq : (box12112_27_gram555_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b2639182813271329271b376768372837263816386327683865265325382)) = box12112_27_gram556_run0 := by decide +kernel

private theorem box12112_27_gram556_run : box12112_27_gram555_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b2639182813271329271b376768372837263816386327683865265325382) = box12112_27_gram556_run0 :=
  box12112_27_gram556_run0_eq

private def box12112_27_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram556_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram556_left : Option (Grid 12) := box12112_27_gram556_leftRows.map Grid.ofRows
private theorem box12112_27_gram556_left_eq : splitChild? row12112Orientation.signs box12112_27_gram556_run0 0 0 2 3 (67842391163588) false = box12112_27_gram556_left := by decide +kernel

private def box12112_27_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram556_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram556_right : Option (Grid 12) := box12112_27_gram556_rightRows.map Grid.ofRows
private theorem box12112_27_gram556_right_eq : splitChild? row12112Orientation.signs box12112_27_gram556_run0 0 0 2 3 (67842391163588) true = box12112_27_gram556_right := by decide +kernel

private def box12112_27_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram556_left.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a19472839183b56353825182b37293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_27_gram557_run0 : Option (Grid 12) := box12112_27_gram557_run0Rows.map Grid.ofRows
private theorem box12112_27_gram557_run0_eq : (box12112_27_gram556_left.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a19472839183b56353825182b37293626532b13281327132513292712130)) = box12112_27_gram557_run0 := by decide +kernel

private theorem box12112_27_gram557_run : box12112_27_gram556_left.bind (run row12112Orientation.signs 19 0xb172713272b1b1a5a19472839183b56353825182b37293626532b13281327132513292712130) = box12112_27_gram557_run0 :=
  box12112_27_gram557_run0_eq

def box12112_27_gram557 : Tree 12 := .close 19 0xb172713272b1b1a5a19472839183b56353825182b37293626532b13281327132513292712130
private theorem box12112_27_gram557_checked : box12112_27_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram557_run (by decide +kernel)

private def box12112_27_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram556_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram558_run0 : Option (Grid 12) := box12112_27_gram558_run0Rows.map Grid.ofRows
private theorem box12112_27_gram558_run0_eq : (box12112_27_gram556_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130)) = box12112_27_gram558_run0 := by decide +kernel

private theorem box12112_27_gram558_run : box12112_27_gram556_right.bind (run row12112Orientation.signs 20 0x217371b272b1b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130) = box12112_27_gram558_run0 :=
  box12112_27_gram558_run0_eq

def box12112_27_gram558 : Tree 12 := .close 20 0x217371b272b1b1a5a194728391837183b563b26353825182b37293626532b1328132513292712130
private theorem box12112_27_gram558_checked : box12112_27_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram558_run (by decide +kernel)

def box12112_27_gram556 : Tree 12 := .split 21 0xb263b372b263b372b263b372b2639182813271329271b376768372837263816386327683865265325382 2 3 (67842391163588) box12112_27_gram557 box12112_27_gram558
private theorem box12112_27_gram556_checked : box12112_27_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram556_run box12112_27_gram556_left_eq box12112_27_gram556_right_eq box12112_27_gram557_checked box12112_27_gram558_checked

private def box12112_27_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram555_right.bind (run row12112Orientation.signs 32 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b26343b265324251b387549695865386b873b863b2636532b3875386b873b863b3726532b263b372b26391825182b37281325132b276428576837283538281628632))).map Grid.toRows)
private def box12112_27_gram559_run0 : Option (Grid 12) := box12112_27_gram559_run0Rows.map Grid.ofRows
private theorem box12112_27_gram559_run0_eq : (box12112_27_gram555_right.bind (run row12112Orientation.signs 32 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b26343b265324251b387549695865386b873b863b2636532b3875386b873b863b3726532b263b372b26391825182b37281325132b276428576837283538281628632)) = box12112_27_gram559_run0 := by decide +kernel

private def box12112_27_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram559_run0.bind (run row12112Orientation.signs 23 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b263))).map Grid.toRows)
private def box12112_27_gram559_run32 : Option (Grid 12) := box12112_27_gram559_run32Rows.map Grid.ofRows
private theorem box12112_27_gram559_run32_eq : (box12112_27_gram559_run0.bind (run row12112Orientation.signs 23 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b263)) = box12112_27_gram559_run32 := by decide +kernel

private theorem box12112_27_gram559_run : box12112_27_gram555_right.bind (run row12112Orientation.signs 55 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b26343b265324251b387549695865386b873b863b2636532b3875386b873b863b3726532b263b372b26391825182b37281325132b276428576837283538281628632) = box12112_27_gram559_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b26343b265324251b387549695865386b873b863b2636532b3875386b873b863b3726532b263b372b26391825182b37281325132b276428576837283538281628632 box12112_27_gram559_run0_eq (box12112_27_gram559_run32_eq)

def box12112_27_gram559 : Tree 12 := .close 55 0x6321619464816451648054bab563845343b2b4324310421040814031431043b242514031b3875496b873b863b26343b265324251b387549695865386b873b863b2636532b3875386b873b863b3726532b263b372b26391825182b37281325132b276428576837283538281628632
private theorem box12112_27_gram559_checked : box12112_27_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram559_run (by decide +kernel)

def box12112_27_gram555 : Tree 12 := .split 5 0x7263b163865265326132 2 8 (-107299416468304) box12112_27_gram556 box12112_27_gram559
private theorem box12112_27_gram555_checked : box12112_27_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram555_run box12112_27_gram555_left_eq box12112_27_gram555_right_eq box12112_27_gram556_checked box12112_27_gram559_checked

def box12112_27_gram547 : Tree 12 := .split 1 0x2130 3 6 (8754010218727) box12112_27_gram548 box12112_27_gram555
private theorem box12112_27_gram547_checked : box12112_27_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram546_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram547_run box12112_27_gram547_left_eq box12112_27_gram547_right_eq box12112_27_gram548_checked box12112_27_gram555_checked

private def box12112_27_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram546_right.bind (run row12112Orientation.signs 5 0x92717283726342532130))).map Grid.toRows)
private def box12112_27_gram560_run0 : Option (Grid 12) := box12112_27_gram560_run0Rows.map Grid.ofRows
private theorem box12112_27_gram560_run0_eq : (box12112_27_gram546_right.bind (run row12112Orientation.signs 5 0x92717283726342532130)) = box12112_27_gram560_run0 := by decide +kernel

private theorem box12112_27_gram560_run : box12112_27_gram546_right.bind (run row12112Orientation.signs 5 0x92717283726342532130) = box12112_27_gram560_run0 :=
  box12112_27_gram560_run0_eq

private def box12112_27_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram560_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram560_left : Option (Grid 12) := box12112_27_gram560_leftRows.map Grid.ofRows
private theorem box12112_27_gram560_left_eq : splitChild? row12112Orientation.signs box12112_27_gram560_run0 0 0 3 6 (8754010218727) false = box12112_27_gram560_left := by decide +kernel

private def box12112_27_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram560_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram560_right : Option (Grid 12) := box12112_27_gram560_rightRows.map Grid.ofRows
private theorem box12112_27_gram560_right_eq : splitChild? row12112Orientation.signs box12112_27_gram560_run0 0 0 3 6 (8754010218727) true = box12112_27_gram560_right := by decide +kernel

private def box12112_27_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram560_left.bind (run row12112Orientation.signs 5 0x76838673936286326032))).map Grid.toRows)
private def box12112_27_gram561_run0 : Option (Grid 12) := box12112_27_gram561_run0Rows.map Grid.ofRows
private theorem box12112_27_gram561_run0_eq : (box12112_27_gram560_left.bind (run row12112Orientation.signs 5 0x76838673936286326032)) = box12112_27_gram561_run0 := by decide +kernel

private theorem box12112_27_gram561_run : box12112_27_gram560_left.bind (run row12112Orientation.signs 5 0x76838673936286326032) = box12112_27_gram561_run0 :=
  box12112_27_gram561_run0_eq

private def box12112_27_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram561_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram561_left : Option (Grid 12) := box12112_27_gram561_leftRows.map Grid.ofRows
private theorem box12112_27_gram561_left_eq : splitChild? row12112Orientation.signs box12112_27_gram561_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram561_left := by decide +kernel

private def box12112_27_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram561_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram561_right : Option (Grid 12) := box12112_27_gram561_rightRows.map Grid.ofRows
private theorem box12112_27_gram561_right_eq : splitChild? row12112Orientation.signs box12112_27_gram561_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram561_right := by decide +kernel

private def box12112_27_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram561_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132))).map Grid.toRows)
private def box12112_27_gram562_run0 : Option (Grid 12) := box12112_27_gram562_run0Rows.map Grid.ofRows
private theorem box12112_27_gram562_run0_eq : (box12112_27_gram561_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132)) = box12112_27_gram562_run0 := by decide +kernel

private theorem box12112_27_gram562_run : box12112_27_gram561_left.bind (run row12112Orientation.signs 8 0x90717063903176837283918386328132) = box12112_27_gram562_run0 :=
  box12112_27_gram562_run0_eq

private def box12112_27_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram562_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram562_left : Option (Grid 12) := box12112_27_gram562_leftRows.map Grid.ofRows
private theorem box12112_27_gram562_left_eq : splitChild? row12112Orientation.signs box12112_27_gram562_run0 0 0 2 3 (83687313733742) false = box12112_27_gram562_left := by decide +kernel

private def box12112_27_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram562_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram562_right : Option (Grid 12) := box12112_27_gram562_rightRows.map Grid.ofRows
private theorem box12112_27_gram562_right_eq : splitChild? row12112Orientation.signs box12112_27_gram562_run0 0 0 2 3 (83687313733742) true = box12112_27_gram562_right := by decide +kernel

private def box12112_27_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram562_left.bind (run row12112Orientation.signs 20 0x61988196918381638692936292719286718386907283906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram563_run0 : Option (Grid 12) := box12112_27_gram563_run0Rows.map Grid.ofRows
private theorem box12112_27_gram563_run0_eq : (box12112_27_gram562_left.bind (run row12112Orientation.signs 20 0x61988196918381638692936292719286718386907283906281528632813261325132603292712130)) = box12112_27_gram563_run0 := by decide +kernel

private theorem box12112_27_gram563_run : box12112_27_gram562_left.bind (run row12112Orientation.signs 20 0x61988196918381638692936292719286718386907283906281528632813261325132603292712130) = box12112_27_gram563_run0 :=
  box12112_27_gram563_run0_eq

def box12112_27_gram563 : Tree 12 := .close 20 0x61988196918381638692936292719286718386907283906281528632813261325132603292712130
private theorem box12112_27_gram563_checked : box12112_27_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram562_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram563_run (by decide +kernel)

private def box12112_27_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram562_right.bind (run row12112Orientation.signs 4 0x8296928686329271))).map Grid.toRows)
private def box12112_27_gram564_run0 : Option (Grid 12) := box12112_27_gram564_run0Rows.map Grid.ofRows
private theorem box12112_27_gram564_run0_eq : (box12112_27_gram562_right.bind (run row12112Orientation.signs 4 0x8296928686329271)) = box12112_27_gram564_run0 := by decide +kernel

private theorem box12112_27_gram564_run : box12112_27_gram562_right.bind (run row12112Orientation.signs 4 0x8296928686329271) = box12112_27_gram564_run0 :=
  box12112_27_gram564_run0_eq

def box12112_27_gram564 : Tree 12 := .close 4 0x8296928686329271
private theorem box12112_27_gram564_checked : box12112_27_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram564_run (by decide +kernel)

def box12112_27_gram562 : Tree 12 := .split 8 0x90717063903176837283918386328132 2 3 (83687313733742) box12112_27_gram563 box12112_27_gram564
private theorem box12112_27_gram562_checked : box12112_27_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram562_run box12112_27_gram562_left_eq box12112_27_gram562_right_eq box12112_27_gram563_checked box12112_27_gram564_checked

private theorem box12112_27_gram565_run : box12112_27_gram561_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram561_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram561_right

private def box12112_27_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram561_right 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram565_left : Option (Grid 12) := box12112_27_gram565_leftRows.map Grid.ofRows
private theorem box12112_27_gram565_left_eq : splitChild? row12112Orientation.signs box12112_27_gram561_right 0 0 2 3 (83687313733742) false = box12112_27_gram565_left := by decide +kernel

private def box12112_27_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram561_right 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram565_right : Option (Grid 12) := box12112_27_gram565_rightRows.map Grid.ofRows
private theorem box12112_27_gram565_right_eq : splitChild? row12112Orientation.signs box12112_27_gram561_right 0 0 2 3 (83687313733742) true = box12112_27_gram565_right := by decide +kernel

private def box12112_27_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram565_left.bind (run row12112Orientation.signs 32 0x72b1b1a5a194b563b263a9829182b372b1729271a2519286b2635182b372b1628632653281327132a19472839183b263538293628652815265328132513292712130))).map Grid.toRows)
private def box12112_27_gram566_run0 : Option (Grid 12) := box12112_27_gram566_run0Rows.map Grid.ofRows
private theorem box12112_27_gram566_run0_eq : (box12112_27_gram565_left.bind (run row12112Orientation.signs 32 0x72b1b1a5a194b563b263a9829182b372b1729271a2519286b2635182b372b1628632653281327132a19472839183b263538293628652815265328132513292712130)) = box12112_27_gram566_run0 := by decide +kernel

private def box12112_27_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram566_run0.bind (run row12112Orientation.signs 1 0x72b1))).map Grid.toRows)
private def box12112_27_gram566_run32 : Option (Grid 12) := box12112_27_gram566_run32Rows.map Grid.ofRows
private theorem box12112_27_gram566_run32_eq : (box12112_27_gram566_run0.bind (run row12112Orientation.signs 1 0x72b1)) = box12112_27_gram566_run32 := by decide +kernel

private theorem box12112_27_gram566_run : box12112_27_gram565_left.bind (run row12112Orientation.signs 33 0x72b1b1a5a194b563b263a9829182b372b1729271a2519286b2635182b372b1628632653281327132a19472839183b263538293628652815265328132513292712130) = box12112_27_gram566_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x72b1b1a5a194b563b263a9829182b372b1729271a2519286b2635182b372b1628632653281327132a19472839183b263538293628652815265328132513292712130 box12112_27_gram566_run0_eq (box12112_27_gram566_run32_eq)

def box12112_27_gram566 : Tree 12 := .close 33 0x72b1b1a5a194b563b263a9829182b372b1729271a2519286b2635182b372b1628632653281327132a19472839183b263538293628652815265328132513292712130
private theorem box12112_27_gram566_checked : box12112_27_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram566_run (by decide +kernel)

private def box12112_27_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram565_right.bind (run row12112Orientation.signs 27 0x948184618690619881969183806386929382936290628132927192867183816386328690907172839183706390628132613260322130))).map Grid.toRows)
private def box12112_27_gram567_run0 : Option (Grid 12) := box12112_27_gram567_run0Rows.map Grid.ofRows
private theorem box12112_27_gram567_run0_eq : (box12112_27_gram565_right.bind (run row12112Orientation.signs 27 0x948184618690619881969183806386929382936290628132927192867183816386328690907172839183706390628132613260322130)) = box12112_27_gram567_run0 := by decide +kernel

private theorem box12112_27_gram567_run : box12112_27_gram565_right.bind (run row12112Orientation.signs 27 0x948184618690619881969183806386929382936290628132927192867183816386328690907172839183706390628132613260322130) = box12112_27_gram567_run0 :=
  box12112_27_gram567_run0_eq

def box12112_27_gram567 : Tree 12 := .close 27 0x948184618690619881969183806386929382936290628132927192867183816386328690907172839183706390628132613260322130
private theorem box12112_27_gram567_checked : box12112_27_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram567_run (by decide +kernel)

def box12112_27_gram565 : Tree 12 := .split 0 0x0 2 3 (83687313733742) box12112_27_gram566 box12112_27_gram567
private theorem box12112_27_gram565_checked : box12112_27_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram565_run box12112_27_gram565_left_eq box12112_27_gram565_right_eq box12112_27_gram566_checked box12112_27_gram567_checked

def box12112_27_gram561 : Tree 12 := .split 5 0x76838673936286326032 2 8 (-107299416468304) box12112_27_gram562 box12112_27_gram565
private theorem box12112_27_gram561_checked : box12112_27_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram561_run box12112_27_gram561_left_eq box12112_27_gram561_right_eq box12112_27_gram562_checked box12112_27_gram565_checked

private def box12112_27_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram560_right.bind (run row12112Orientation.signs 4 0x9021867393626032))).map Grid.toRows)
private def box12112_27_gram568_run0 : Option (Grid 12) := box12112_27_gram568_run0Rows.map Grid.ofRows
private theorem box12112_27_gram568_run0_eq : (box12112_27_gram560_right.bind (run row12112Orientation.signs 4 0x9021867393626032)) = box12112_27_gram568_run0 := by decide +kernel

private theorem box12112_27_gram568_run : box12112_27_gram560_right.bind (run row12112Orientation.signs 4 0x9021867393626032) = box12112_27_gram568_run0 :=
  box12112_27_gram568_run0_eq

private def box12112_27_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram568_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram568_left : Option (Grid 12) := box12112_27_gram568_leftRows.map Grid.ofRows
private theorem box12112_27_gram568_left_eq : splitChild? row12112Orientation.signs box12112_27_gram568_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram568_left := by decide +kernel

private def box12112_27_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram568_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram568_right : Option (Grid 12) := box12112_27_gram568_rightRows.map Grid.ofRows
private theorem box12112_27_gram568_right_eq : splitChild? row12112Orientation.signs box12112_27_gram568_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram568_right := by decide +kernel

private def box12112_27_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram568_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_27_gram569_run0 : Option (Grid 12) := box12112_27_gram569_run0Rows.map Grid.ofRows
private theorem box12112_27_gram569_run0_eq : (box12112_27_gram568_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_27_gram569_run0 := by decide +kernel

private theorem box12112_27_gram569_run : box12112_27_gram568_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_27_gram569_run0 :=
  box12112_27_gram569_run0_eq

private def box12112_27_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram569_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram569_left : Option (Grid 12) := box12112_27_gram569_leftRows.map Grid.ofRows
private theorem box12112_27_gram569_left_eq : splitChild? row12112Orientation.signs box12112_27_gram569_run0 0 0 2 3 (83687313733742) false = box12112_27_gram569_left := by decide +kernel

private def box12112_27_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram569_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram569_right : Option (Grid 12) := box12112_27_gram569_rightRows.map Grid.ofRows
private theorem box12112_27_gram569_right_eq : splitChild? row12112Orientation.signs box12112_27_gram569_run0 0 0 2 3 (83687313733742) true = box12112_27_gram569_right := by decide +kernel

private def box12112_27_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram569_left.bind (run row12112Orientation.signs 32 0x80418421429681964096908661946483918381639362906284914321869042109286918381638063936290624391927190714031869092869183718381638063936290624391907186909286918371838163806370639362763292719071869072839183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram570_run0 : Option (Grid 12) := box12112_27_gram570_run0Rows.map Grid.ofRows
private theorem box12112_27_gram570_run0_eq : (box12112_27_gram569_left.bind (run row12112Orientation.signs 32 0x80418421429681964096908661946483918381639362906284914321869042109286918381638063936290624391927190714031869092869183718381638063936290624391907186909286918371838163806370639362763292719071869072839183718370639362906281528632813261325132603292712130)) = box12112_27_gram570_run0 := by decide +kernel

private def box12112_27_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram570_run0.bind (run row12112Orientation.signs 30 0x804184214296819640969086619464839183816393629062849143218690421092869183816380639362906243919271907140318690928691837183))).map Grid.toRows)
private def box12112_27_gram570_run32 : Option (Grid 12) := box12112_27_gram570_run32Rows.map Grid.ofRows
private theorem box12112_27_gram570_run32_eq : (box12112_27_gram570_run0.bind (run row12112Orientation.signs 30 0x804184214296819640969086619464839183816393629062849143218690421092869183816380639362906243919271907140318690928691837183)) = box12112_27_gram570_run32 := by decide +kernel

private theorem box12112_27_gram570_run : box12112_27_gram569_left.bind (run row12112Orientation.signs 62 0x80418421429681964096908661946483918381639362906284914321869042109286918381638063936290624391927190714031869092869183718381638063936290624391907186909286918371838163806370639362763292719071869072839183718370639362906281528632813261325132603292712130) = box12112_27_gram570_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x80418421429681964096908661946483918381639362906284914321869042109286918381638063936290624391927190714031869092869183718381638063936290624391907186909286918371838163806370639362763292719071869072839183718370639362906281528632813261325132603292712130 box12112_27_gram570_run0_eq (box12112_27_gram570_run32_eq)

def box12112_27_gram570 : Tree 12 := .close 62 0x80418421429681964096908661946483918381639362906284914321869042109286918381638063936290624391927190714031869092869183718381638063936290624391907186909286918371838163806370639362763292719071869072839183718370639362906281528632813261325132603292712130
private theorem box12112_27_gram570_checked : box12112_27_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram569_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram570_run (by decide +kernel)

private def box12112_27_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram569_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293628132927192867283863261322130))).map Grid.toRows)
private def box12112_27_gram571_run0 : Option (Grid 12) := box12112_27_gram571_run0Rows.map Grid.ofRows
private theorem box12112_27_gram571_run0_eq : (box12112_27_gram569_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293628132927192867283863261322130)) = box12112_27_gram571_run0 := by decide +kernel

private theorem box12112_27_gram571_run : box12112_27_gram569_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293628132927192867283863261322130) = box12112_27_gram571_run0 :=
  box12112_27_gram571_run0_eq

def box12112_27_gram571 : Tree 12 := .close 13 0x8196819391838692938293628132927192867283863261322130
private theorem box12112_27_gram571_checked : box12112_27_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram569_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram571_run (by decide +kernel)

def box12112_27_gram569 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (83687313733742) box12112_27_gram570 box12112_27_gram571
private theorem box12112_27_gram569_checked : box12112_27_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram568_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram569_run box12112_27_gram569_left_eq box12112_27_gram569_right_eq box12112_27_gram570_checked box12112_27_gram571_checked

private theorem box12112_27_gram572_run : box12112_27_gram568_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram568_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram568_right

private def box12112_27_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram568_right 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram572_left : Option (Grid 12) := box12112_27_gram572_leftRows.map Grid.ofRows
private theorem box12112_27_gram572_left_eq : splitChild? row12112Orientation.signs box12112_27_gram568_right 0 0 2 3 (83687313733742) false = box12112_27_gram572_left := by decide +kernel

private def box12112_27_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram568_right 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram572_right : Option (Grid 12) := box12112_27_gram572_rightRows.map Grid.ofRows
private theorem box12112_27_gram572_right_eq : splitChild? row12112Orientation.signs box12112_27_gram568_right 0 0 2 3 (83687313733742) true = box12112_27_gram572_right := by decide +kernel

private def box12112_27_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram572_left.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172b263b372a1949183b2635182b372936265328132713292717283b263b16353828152613251322130))).map Grid.toRows)
private def box12112_27_gram573_run0 : Option (Grid 12) := box12112_27_gram573_run0Rows.map Grid.ofRows
private theorem box12112_27_gram573_run0_eq : (box12112_27_gram572_left.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172b263b372a1949183b2635182b372936265328132713292717283b263b16353828152613251322130)) = box12112_27_gram573_run0 := by decide +kernel

private theorem box12112_27_gram573_run : box12112_27_gram572_left.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172b263b372a1949183b2635182b372936265328132713292717283b263b16353828152613251322130) = box12112_27_gram573_run0 :=
  box12112_27_gram573_run0_eq

def box12112_27_gram573 : Tree 12 := .close 26 0x825151bab1a5b563b372b172b263b372a1949183b2635182b372936265328132713292717283b263b16353828152613251322130
private theorem box12112_27_gram573_checked : box12112_27_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram573_run (by decide +kernel)

private def box12112_27_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram572_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869090717063763292717283918390628132613260322130))).map Grid.toRows)
private def box12112_27_gram574_run0 : Option (Grid 12) := box12112_27_gram574_run0Rows.map Grid.ofRows
private theorem box12112_27_gram574_run0_eq : (box12112_27_gram572_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869090717063763292717283918390628132613260322130)) = box12112_27_gram574_run0 := by decide +kernel

private theorem box12112_27_gram574_run : box12112_27_gram572_right.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869090717063763292717283918390628132613260322130) = box12112_27_gram574_run0 :=
  box12112_27_gram574_run0_eq

def box12112_27_gram574 : Tree 12 := .close 22 0x6194648164808491918393628132928681638632869090717063763292717283918390628132613260322130
private theorem box12112_27_gram574_checked : box12112_27_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram574_run (by decide +kernel)

def box12112_27_gram572 : Tree 12 := .split 0 0x0 2 3 (83687313733742) box12112_27_gram573 box12112_27_gram574
private theorem box12112_27_gram572_checked : box12112_27_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram568_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram572_run box12112_27_gram572_left_eq box12112_27_gram572_right_eq box12112_27_gram573_checked box12112_27_gram574_checked

def box12112_27_gram568 : Tree 12 := .split 4 0x9021867393626032 2 8 (-107299416468304) box12112_27_gram569 box12112_27_gram572
private theorem box12112_27_gram568_checked : box12112_27_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram568_run box12112_27_gram568_left_eq box12112_27_gram568_right_eq box12112_27_gram569_checked box12112_27_gram572_checked

def box12112_27_gram560 : Tree 12 := .split 5 0x92717283726342532130 3 6 (8754010218727) box12112_27_gram561 box12112_27_gram568
private theorem box12112_27_gram560_checked : box12112_27_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram560_run box12112_27_gram560_left_eq box12112_27_gram560_right_eq box12112_27_gram561_checked box12112_27_gram568_checked

def box12112_27_gram546 : Tree 12 := .split 0 0x0 2 3 (75764852448665) box12112_27_gram547 box12112_27_gram560
private theorem box12112_27_gram546_checked : box12112_27_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram546_run box12112_27_gram546_left_eq box12112_27_gram546_right_eq box12112_27_gram547_checked box12112_27_gram560_checked

private def box12112_27_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram545_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram575_run0 : Option (Grid 12) := box12112_27_gram575_run0Rows.map Grid.ofRows
private theorem box12112_27_gram575_run0_eq : (box12112_27_gram545_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram575_run0 := by decide +kernel

private theorem box12112_27_gram575_run : box12112_27_gram545_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram575_run0 :=
  box12112_27_gram575_run0_eq

private def box12112_27_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram575_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram575_left : Option (Grid 12) := box12112_27_gram575_leftRows.map Grid.ofRows
private theorem box12112_27_gram575_left_eq : splitChild? row12112Orientation.signs box12112_27_gram575_run0 0 0 2 3 (75764852448665) false = box12112_27_gram575_left := by decide +kernel

private def box12112_27_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram575_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram575_right : Option (Grid 12) := box12112_27_gram575_rightRows.map Grid.ofRows
private theorem box12112_27_gram575_right_eq : splitChild? row12112Orientation.signs box12112_27_gram575_run0 0 0 2 3 (75764852448665) true = box12112_27_gram575_right := by decide +kernel

private def box12112_27_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram575_left.bind (run row12112Orientation.signs 32 0x6432423143214310421043b242514031b38754969586b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b3726532b263b37286327283b26372635382865265322130))).map Grid.toRows)
private def box12112_27_gram576_run0 : Option (Grid 12) := box12112_27_gram576_run0Rows.map Grid.ofRows
private theorem box12112_27_gram576_run0_eq : (box12112_27_gram575_left.bind (run row12112Orientation.signs 32 0x6432423143214310421043b242514031b38754969586b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b3726532b263b37286327283b26372635382865265322130)) = box12112_27_gram576_run0 := by decide +kernel

private def box12112_27_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram576_run0.bind (run row12112Orientation.signs 17 0x6432423143214310421043b242514031b38754969586b873b26343b2b83265325132))).map Grid.toRows)
private def box12112_27_gram576_run32 : Option (Grid 12) := box12112_27_gram576_run32Rows.map Grid.ofRows
private theorem box12112_27_gram576_run32_eq : (box12112_27_gram576_run0.bind (run row12112Orientation.signs 17 0x6432423143214310421043b242514031b38754969586b873b26343b2b83265325132)) = box12112_27_gram576_run32 := by decide +kernel

private theorem box12112_27_gram576_run : box12112_27_gram575_left.bind (run row12112Orientation.signs 49 0x6432423143214310421043b242514031b38754969586b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b3726532b263b37286327283b26372635382865265322130) = box12112_27_gram576_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x6432423143214310421043b242514031b38754969586b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b3726532b263b37286327283b26372635382865265322130 box12112_27_gram576_run0_eq (box12112_27_gram576_run32_eq)

def box12112_27_gram576 : Tree 12 := .close 49 0x6432423143214310421043b242514031b38754969586b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b3726532b263b37286327283b26372635382865265322130
private theorem box12112_27_gram576_checked : box12112_27_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram576_run (by decide +kernel)

private def box12112_27_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram575_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_27_gram577_run0 : Option (Grid 12) := box12112_27_gram577_run0Rows.map Grid.ofRows
private theorem box12112_27_gram577_run0_eq : (box12112_27_gram575_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_27_gram577_run0 := by decide +kernel

private theorem box12112_27_gram577_run : box12112_27_gram575_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_27_gram577_run0 :=
  box12112_27_gram577_run0_eq

private def box12112_27_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram577_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram577_left : Option (Grid 12) := box12112_27_gram577_leftRows.map Grid.ofRows
private theorem box12112_27_gram577_left_eq : splitChild? row12112Orientation.signs box12112_27_gram577_run0 0 0 3 6 (8754010218727) false = box12112_27_gram577_left := by decide +kernel

private def box12112_27_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram577_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram577_right : Option (Grid 12) := box12112_27_gram577_rightRows.map Grid.ofRows
private theorem box12112_27_gram577_right_eq : splitChild? row12112Orientation.signs box12112_27_gram577_run0 0 0 3 6 (8754010218727) true = box12112_27_gram577_right := by decide +kernel

private def box12112_27_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram577_left.bind (run row12112Orientation.signs 6 0x8673763272837263b1636132))).map Grid.toRows)
private def box12112_27_gram578_run0 : Option (Grid 12) := box12112_27_gram578_run0Rows.map Grid.ofRows
private theorem box12112_27_gram578_run0_eq : (box12112_27_gram577_left.bind (run row12112Orientation.signs 6 0x8673763272837263b1636132)) = box12112_27_gram578_run0 := by decide +kernel

private theorem box12112_27_gram578_run : box12112_27_gram577_left.bind (run row12112Orientation.signs 6 0x8673763272837263b1636132) = box12112_27_gram578_run0 :=
  box12112_27_gram578_run0_eq

private def box12112_27_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram578_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram578_left : Option (Grid 12) := box12112_27_gram578_leftRows.map Grid.ofRows
private theorem box12112_27_gram578_left_eq : splitChild? row12112Orientation.signs box12112_27_gram578_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram578_left := by decide +kernel

private def box12112_27_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram578_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram578_right : Option (Grid 12) := box12112_27_gram578_rightRows.map Grid.ofRows
private theorem box12112_27_gram578_right_eq : splitChild? row12112Orientation.signs box12112_27_gram578_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram578_right := by decide +kernel

private def box12112_27_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram578_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_27_gram579_run0 : Option (Grid 12) := box12112_27_gram579_run0Rows.map Grid.ofRows
private theorem box12112_27_gram579_run0_eq : (box12112_27_gram578_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b372b263)) = box12112_27_gram579_run0 := by decide +kernel

private theorem box12112_27_gram579_run : box12112_27_gram578_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b372b263) = box12112_27_gram579_run0 :=
  box12112_27_gram579_run0_eq

private def box12112_27_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram579_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram579_left : Option (Grid 12) := box12112_27_gram579_leftRows.map Grid.ofRows
private theorem box12112_27_gram579_left_eq : splitChild? row12112Orientation.signs box12112_27_gram579_run0 0 0 2 3 (83687313733742) false = box12112_27_gram579_left := by decide +kernel

private def box12112_27_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram579_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram579_right : Option (Grid 12) := box12112_27_gram579_rightRows.map Grid.ofRows
private theorem box12112_27_gram579_right_eq : splitChild? row12112Orientation.signs box12112_27_gram579_run0 0 0 2 3 (83687313733742) true = box12112_27_gram579_right := by decide +kernel

private def box12112_27_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram579_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132))).map Grid.toRows)
private def box12112_27_gram580_run0 : Option (Grid 12) := box12112_27_gram580_run0Rows.map Grid.ofRows
private theorem box12112_27_gram580_run0_eq : (box12112_27_gram579_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132)) = box12112_27_gram580_run0 := by decide +kernel

private theorem box12112_27_gram580_run : box12112_27_gram579_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132) = box12112_27_gram580_run0 :=
  box12112_27_gram580_run0_eq

def box12112_27_gram580 : Tree 12 := .close 9 0x619491846483438184619182863281326132
private theorem box12112_27_gram580_checked : box12112_27_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram580_run (by decide +kernel)

private def box12112_27_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram579_right.bind (run row12112Orientation.signs 30 0xb142b43242818431432143104210b1a54285a194b563b2639182b372b1725461928672837183b263658253825182b372863281326132513240212130))).map Grid.toRows)
private def box12112_27_gram581_run0 : Option (Grid 12) := box12112_27_gram581_run0Rows.map Grid.ofRows
private theorem box12112_27_gram581_run0_eq : (box12112_27_gram579_right.bind (run row12112Orientation.signs 30 0xb142b43242818431432143104210b1a54285a194b563b2639182b372b1725461928672837183b263658253825182b372863281326132513240212130)) = box12112_27_gram581_run0 := by decide +kernel

private theorem box12112_27_gram581_run : box12112_27_gram579_right.bind (run row12112Orientation.signs 30 0xb142b43242818431432143104210b1a54285a194b563b2639182b372b1725461928672837183b263658253825182b372863281326132513240212130) = box12112_27_gram581_run0 :=
  box12112_27_gram581_run0_eq

def box12112_27_gram581 : Tree 12 := .close 30 0xb142b43242818431432143104210b1a54285a194b563b2639182b372b1725461928672837183b263658253825182b372863281326132513240212130
private theorem box12112_27_gram581_checked : box12112_27_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram581_run (by decide +kernel)

def box12112_27_gram579 : Tree 12 := .split 9 0xb263b372b263b372b263b372b263b372b263 2 3 (83687313733742) box12112_27_gram580 box12112_27_gram581
private theorem box12112_27_gram579_checked : box12112_27_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram579_run box12112_27_gram579_left_eq box12112_27_gram579_right_eq box12112_27_gram580_checked box12112_27_gram581_checked

private def box12112_27_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram578_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_27_gram582_run0 : Option (Grid 12) := box12112_27_gram582_run0Rows.map Grid.ofRows
private theorem box12112_27_gram582_run0_eq : (box12112_27_gram578_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_27_gram582_run0 := by decide +kernel

private theorem box12112_27_gram582_run : box12112_27_gram578_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_27_gram582_run0 :=
  box12112_27_gram582_run0_eq

def box12112_27_gram582 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_27_gram582_checked : box12112_27_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram578_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram582_run (by decide +kernel)

def box12112_27_gram578 : Tree 12 := .split 6 0x8673763272837263b1636132 2 8 (-84708178831133) box12112_27_gram579 box12112_27_gram582
private theorem box12112_27_gram578_checked : box12112_27_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram578_run box12112_27_gram578_left_eq box12112_27_gram578_right_eq box12112_27_gram579_checked box12112_27_gram582_checked

private def box12112_27_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram577_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_27_gram583_run0 : Option (Grid 12) := box12112_27_gram583_run0Rows.map Grid.ofRows
private theorem box12112_27_gram583_run0_eq : (box12112_27_gram577_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_27_gram583_run0 := by decide +kernel

private theorem box12112_27_gram583_run : box12112_27_gram577_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_27_gram583_run0 :=
  box12112_27_gram583_run0_eq

private def box12112_27_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram583_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram583_left : Option (Grid 12) := box12112_27_gram583_leftRows.map Grid.ofRows
private theorem box12112_27_gram583_left_eq : splitChild? row12112Orientation.signs box12112_27_gram583_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram583_left := by decide +kernel

private def box12112_27_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram583_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram583_right : Option (Grid 12) := box12112_27_gram583_rightRows.map Grid.ofRows
private theorem box12112_27_gram583_right_eq : splitChild? row12112Orientation.signs box12112_27_gram583_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram583_right := by decide +kernel

private theorem box12112_27_gram584_run : box12112_27_gram583_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram583_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram583_left

private def box12112_27_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram583_left 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram584_left : Option (Grid 12) := box12112_27_gram584_leftRows.map Grid.ofRows
private theorem box12112_27_gram584_left_eq : splitChild? row12112Orientation.signs box12112_27_gram583_left 0 0 2 3 (83687313733742) false = box12112_27_gram584_left := by decide +kernel

private def box12112_27_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram583_left 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram584_right : Option (Grid 12) := box12112_27_gram584_rightRows.map Grid.ofRows
private theorem box12112_27_gram584_right_eq : splitChild? row12112Orientation.signs box12112_27_gram583_left 0 0 2 3 (83687313733742) true = box12112_27_gram584_right := by decide +kernel

private def box12112_27_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram584_left.bind (run row12112Orientation.signs 21 0x805484535482438140818461546142515496958684656582538251825082863281326132513280322130))).map Grid.toRows)
private def box12112_27_gram585_run0 : Option (Grid 12) := box12112_27_gram585_run0Rows.map Grid.ofRows
private theorem box12112_27_gram585_run0_eq : (box12112_27_gram584_left.bind (run row12112Orientation.signs 21 0x805484535482438140818461546142515496958684656582538251825082863281326132513280322130)) = box12112_27_gram585_run0 := by decide +kernel

private theorem box12112_27_gram585_run : box12112_27_gram584_left.bind (run row12112Orientation.signs 21 0x805484535482438140818461546142515496958684656582538251825082863281326132513280322130) = box12112_27_gram585_run0 :=
  box12112_27_gram585_run0_eq

def box12112_27_gram585 : Tree 12 := .close 21 0x805484535482438140818461546142515496958684656582538251825082863281326132513280322130
private theorem box12112_27_gram585_checked : box12112_27_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram584_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram585_run (by decide +kernel)

private def box12112_27_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram584_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130))).map Grid.toRows)
private def box12112_27_gram586_run0 : Option (Grid 12) := box12112_27_gram586_run0Rows.map Grid.ofRows
private theorem box12112_27_gram586_run0_eq : (box12112_27_gram584_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130)) = box12112_27_gram586_run0 := by decide +kernel

private theorem box12112_27_gram586_run : box12112_27_gram584_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130) = box12112_27_gram586_run0 :=
  box12112_27_gram586_run0_eq

def box12112_27_gram586 : Tree 12 := .close 10 0x6194918464834381846191828632813261322130
private theorem box12112_27_gram586_checked : box12112_27_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram584_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram586_run (by decide +kernel)

def box12112_27_gram584 : Tree 12 := .split 0 0x0 2 3 (83687313733742) box12112_27_gram585 box12112_27_gram586
private theorem box12112_27_gram584_checked : box12112_27_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram583_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram584_run box12112_27_gram584_left_eq box12112_27_gram584_right_eq box12112_27_gram585_checked box12112_27_gram586_checked

private def box12112_27_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram583_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_27_gram587_run0 : Option (Grid 12) := box12112_27_gram587_run0Rows.map Grid.ofRows
private theorem box12112_27_gram587_run0_eq : (box12112_27_gram583_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_27_gram587_run0 := by decide +kernel

private theorem box12112_27_gram587_run : box12112_27_gram583_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_27_gram587_run0 :=
  box12112_27_gram587_run0_eq

def box12112_27_gram587 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_27_gram587_checked : box12112_27_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram587_run (by decide +kernel)

def box12112_27_gram583 : Tree 12 := .split 3 0x865265326132 2 8 (-84708178831133) box12112_27_gram584 box12112_27_gram587
private theorem box12112_27_gram583_checked : box12112_27_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram583_run box12112_27_gram583_left_eq box12112_27_gram583_right_eq box12112_27_gram584_checked box12112_27_gram587_checked

def box12112_27_gram577 : Tree 12 := .split 2 0x42102130 3 6 (8754010218727) box12112_27_gram578 box12112_27_gram583
private theorem box12112_27_gram577_checked : box12112_27_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram575_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram577_run box12112_27_gram577_left_eq box12112_27_gram577_right_eq box12112_27_gram578_checked box12112_27_gram583_checked

def box12112_27_gram575 : Tree 12 := .split 1 0x4285 2 3 (75764852448665) box12112_27_gram576 box12112_27_gram577
private theorem box12112_27_gram575_checked : box12112_27_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram545_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram575_run box12112_27_gram575_left_eq box12112_27_gram575_right_eq box12112_27_gram576_checked box12112_27_gram577_checked

def box12112_27_gram545 : Tree 12 := .split 3 0x512050636532 2 8 (-96003797649718) box12112_27_gram546 box12112_27_gram575
theorem box12112_27_gram545_checked : box12112_27_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram545_run box12112_27_gram545_left_eq box12112_27_gram545_right_eq box12112_27_gram546_checked box12112_27_gram575_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
