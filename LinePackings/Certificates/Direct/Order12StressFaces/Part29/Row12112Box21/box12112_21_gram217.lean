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
private def box12112_21_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram216_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_21_gram217_run0 : Option (Grid 12) := box12112_21_gram217_run0Rows.map Grid.ofRows
private theorem box12112_21_gram217_run0_eq : (box12112_21_gram216_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_21_gram217_run0 := by decide +kernel

private theorem box12112_21_gram217_run : box12112_21_gram216_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_21_gram217_run0 :=
  box12112_21_gram217_run0_eq

private def box12112_21_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram217_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram217_left : Option (Grid 12) := box12112_21_gram217_leftRows.map Grid.ofRows
private theorem box12112_21_gram217_left_eq : splitChild? row12112Orientation.signs box12112_21_gram217_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram217_left := by decide +kernel

private def box12112_21_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram217_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram217_right : Option (Grid 12) := box12112_21_gram217_rightRows.map Grid.ofRows
private theorem box12112_21_gram217_right_eq : splitChild? row12112Orientation.signs box12112_21_gram217_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram217_right := by decide +kernel

private theorem box12112_21_gram218_run : box12112_21_gram217_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram217_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram217_left

private def box12112_21_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram217_left 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram218_left : Option (Grid 12) := box12112_21_gram218_leftRows.map Grid.ofRows
private theorem box12112_21_gram218_left_eq : splitChild? row12112Orientation.signs box12112_21_gram217_left 0 0 2 3 (38160245881322) false = box12112_21_gram218_left := by decide +kernel

private def box12112_21_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram217_left 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram218_right : Option (Grid 12) := box12112_21_gram218_rightRows.map Grid.ofRows
private theorem box12112_21_gram218_right_eq : splitChild? row12112Orientation.signs box12112_21_gram217_left 0 0 2 3 (38160245881322) true = box12112_21_gram218_right := by decide +kernel

private def box12112_21_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram218_left.bind (run row12112Orientation.signs 4 0x7683728386526532))).map Grid.toRows)
private def box12112_21_gram219_run0 : Option (Grid 12) := box12112_21_gram219_run0Rows.map Grid.ofRows
private theorem box12112_21_gram219_run0_eq : (box12112_21_gram218_left.bind (run row12112Orientation.signs 4 0x7683728386526532)) = box12112_21_gram219_run0 := by decide +kernel

private theorem box12112_21_gram219_run : box12112_21_gram218_left.bind (run row12112Orientation.signs 4 0x7683728386526532) = box12112_21_gram219_run0 :=
  box12112_21_gram219_run0_eq

private def box12112_21_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram219_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram219_left : Option (Grid 12) := box12112_21_gram219_leftRows.map Grid.ofRows
private theorem box12112_21_gram219_left_eq : splitChild? row12112Orientation.signs box12112_21_gram219_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram219_left := by decide +kernel

private def box12112_21_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram219_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram219_right : Option (Grid 12) := box12112_21_gram219_rightRows.map Grid.ofRows
private theorem box12112_21_gram219_right_eq : splitChild? row12112Orientation.signs box12112_21_gram219_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram219_right := by decide +kernel

private def box12112_21_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram219_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_21_gram220_run0 : Option (Grid 12) := box12112_21_gram220_run0Rows.map Grid.ofRows
private theorem box12112_21_gram220_run0_eq : (box12112_21_gram219_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_21_gram220_run0 := by decide +kernel

private theorem box12112_21_gram220_run : box12112_21_gram219_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_21_gram220_run0 :=
  box12112_21_gram220_run0_eq

private def box12112_21_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram220_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram220_left : Option (Grid 12) := box12112_21_gram220_leftRows.map Grid.ofRows
private theorem box12112_21_gram220_left_eq : splitChild? row12112Orientation.signs box12112_21_gram220_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram220_left := by decide +kernel

private def box12112_21_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram220_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram220_right : Option (Grid 12) := box12112_21_gram220_rightRows.map Grid.ofRows
private theorem box12112_21_gram220_right_eq : splitChild? row12112Orientation.signs box12112_21_gram220_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram220_right := by decide +kernel

private def box12112_21_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram220_left.bind (run row12112Orientation.signs 4 0x7285753272857283))).map Grid.toRows)
private def box12112_21_gram221_run0 : Option (Grid 12) := box12112_21_gram221_run0Rows.map Grid.ofRows
private theorem box12112_21_gram221_run0_eq : (box12112_21_gram220_left.bind (run row12112Orientation.signs 4 0x7285753272857283)) = box12112_21_gram221_run0 := by decide +kernel

private theorem box12112_21_gram221_run : box12112_21_gram220_left.bind (run row12112Orientation.signs 4 0x7285753272857283) = box12112_21_gram221_run0 :=
  box12112_21_gram221_run0_eq

private def box12112_21_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram221_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram221_left : Option (Grid 12) := box12112_21_gram221_leftRows.map Grid.ofRows
private theorem box12112_21_gram221_left_eq : splitChild? row12112Orientation.signs box12112_21_gram221_run0 0 0 2 3 (31555424036841) false = box12112_21_gram221_left := by decide +kernel

private def box12112_21_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram221_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram221_right : Option (Grid 12) := box12112_21_gram221_rightRows.map Grid.ofRows
private theorem box12112_21_gram221_right_eq : splitChild? row12112Orientation.signs box12112_21_gram221_run0 0 0 2 3 (31555424036841) true = box12112_21_gram221_right := by decide +kernel

private def box12112_21_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram221_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154bab263b372b532b263b372b263b372b263b163b372a194b263b37291729286b2638163b372863271324210b2767283516350628652763265326132513260322130))).map Grid.toRows)
private def box12112_21_gram222_run0 : Option (Grid 12) := box12112_21_gram222_run0Rows.map Grid.ofRows
private theorem box12112_21_gram222_run0_eq : (box12112_21_gram221_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154bab263b372b532b263b372b263b372b263b163b372a194b263b37291729286b2638163b372863271324210b2767283516350628652763265326132513260322130)) = box12112_21_gram222_run0 := by decide +kernel

private def box12112_21_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram222_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154ba))).map Grid.toRows)
private def box12112_21_gram222_run32 : Option (Grid 12) := box12112_21_gram222_run32Rows.map Grid.ofRows
private theorem box12112_21_gram222_run32_eq : (box12112_21_gram222_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154ba)) = box12112_21_gram222_run32 := by decide +kernel

private theorem box12112_21_gram222_run : box12112_21_gram221_left.bind (run row12112Orientation.signs 52 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154bab263b372b532b263b372b263b372b263b163b372a194b263b37291729286b2638163b372863271324210b2767283516350628652763265326132513260322130) = box12112_21_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154bab263b372b532b263b372b263b372b263b163b372a194b263b37291729286b2638163b372863271324210b2767283516350628652763265326132513260322130 box12112_21_gram222_run0_eq (box12112_21_gram222_run32_eq)

def box12112_21_gram222 : Tree 12 := .close 52 0x51baa1b8a8b5b1a4a154b432b1324231431054ba43b2b832b4324251405154bab532b432425154bab263b372b532b263b372b263b372b263b163b372a194b263b37291729286b2638163b372863271324210b2767283516350628652763265326132513260322130
private theorem box12112_21_gram222_checked : box12112_21_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram222_run (by decide +kernel)

private def box12112_21_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram221_right.bind (run row12112Orientation.signs 21 0x619464818490906240819071703284919031819692869183936281528632813261325132603292712130))).map Grid.toRows)
private def box12112_21_gram223_run0 : Option (Grid 12) := box12112_21_gram223_run0Rows.map Grid.ofRows
private theorem box12112_21_gram223_run0_eq : (box12112_21_gram221_right.bind (run row12112Orientation.signs 21 0x619464818490906240819071703284919031819692869183936281528632813261325132603292712130)) = box12112_21_gram223_run0 := by decide +kernel

private theorem box12112_21_gram223_run : box12112_21_gram221_right.bind (run row12112Orientation.signs 21 0x619464818490906240819071703284919031819692869183936281528632813261325132603292712130) = box12112_21_gram223_run0 :=
  box12112_21_gram223_run0_eq

def box12112_21_gram223 : Tree 12 := .close 21 0x619464818490906240819071703284919031819692869183936281528632813261325132603292712130
private theorem box12112_21_gram223_checked : box12112_21_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram223_run (by decide +kernel)

def box12112_21_gram221 : Tree 12 := .split 4 0x7285753272857283 2 3 (31555424036841) box12112_21_gram222 box12112_21_gram223
private theorem box12112_21_gram221_checked : box12112_21_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram221_run box12112_21_gram221_left_eq box12112_21_gram221_right_eq box12112_21_gram222_checked box12112_21_gram223_checked

private def box12112_21_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram220_right.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b163b372917271329286b2767683728353828632))).map Grid.toRows)
private def box12112_21_gram224_run0 : Option (Grid 12) := box12112_21_gram224_run0Rows.map Grid.ofRows
private theorem box12112_21_gram224_run0_eq : (box12112_21_gram220_right.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b163b372917271329286b2767683728353828632)) = box12112_21_gram224_run0 := by decide +kernel

private theorem box12112_21_gram224_run : box12112_21_gram220_right.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b163b372917271329286b2767683728353828632) = box12112_21_gram224_run0 :=
  box12112_21_gram224_run0_eq

private def box12112_21_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram224_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram224_left : Option (Grid 12) := box12112_21_gram224_leftRows.map Grid.ofRows
private theorem box12112_21_gram224_left_eq : splitChild? row12112Orientation.signs box12112_21_gram224_run0 0 0 2 3 (31555424036841) false = box12112_21_gram224_left := by decide +kernel

private def box12112_21_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram224_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram224_right : Option (Grid 12) := box12112_21_gram224_rightRows.map Grid.ofRows
private theorem box12112_21_gram224_right_eq : splitChild? row12112Orientation.signs box12112_21_gram224_run0 0 0 2 3 (31555424036841) true = box12112_21_gram224_right := by decide +kernel

private def box12112_21_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram224_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b1327283816351635382863261322130))).map Grid.toRows)
private def box12112_21_gram225_run0 : Option (Grid 12) := box12112_21_gram225_run0Rows.map Grid.ofRows
private theorem box12112_21_gram225_run0_eq : (box12112_21_gram224_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b1327283816351635382863261322130)) = box12112_21_gram225_run0 := by decide +kernel

private theorem box12112_21_gram225_run : box12112_21_gram224_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b1327283816351635382863261322130) = box12112_21_gram225_run0 :=
  box12112_21_gram225_run0_eq

def box12112_21_gram225 : Tree 12 := .close 19 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b1327283816351635382863261322130
private theorem box12112_21_gram225_checked : box12112_21_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram225_run (by decide +kernel)

private def box12112_21_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram226_run0 : Option (Grid 12) := box12112_21_gram226_run0Rows.map Grid.ofRows
private theorem box12112_21_gram226_run0_eq : (box12112_21_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_21_gram226_run0 := by decide +kernel

private theorem box12112_21_gram226_run : box12112_21_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_21_gram226_run0 :=
  box12112_21_gram226_run0_eq

def box12112_21_gram226 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_21_gram226_checked : box12112_21_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram226_run (by decide +kernel)

def box12112_21_gram224 : Tree 12 := .split 16 0xb372b263b372b263b372b263b163b372917271329286b2767683728353828632 2 3 (31555424036841) box12112_21_gram225 box12112_21_gram226
private theorem box12112_21_gram224_checked : box12112_21_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram224_run box12112_21_gram224_left_eq box12112_21_gram224_right_eq box12112_21_gram225_checked box12112_21_gram226_checked

def box12112_21_gram220 : Tree 12 := .split 2 0x75637632 2 8 (-150695091889020) box12112_21_gram221 box12112_21_gram224
private theorem box12112_21_gram220_checked : box12112_21_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram220_run box12112_21_gram220_left_eq box12112_21_gram220_right_eq box12112_21_gram221_checked box12112_21_gram224_checked

private def box12112_21_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram219_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_21_gram227_run0 : Option (Grid 12) := box12112_21_gram227_run0Rows.map Grid.ofRows
private theorem box12112_21_gram227_run0_eq : (box12112_21_gram219_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_21_gram227_run0 := by decide +kernel

private theorem box12112_21_gram227_run : box12112_21_gram219_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_21_gram227_run0 :=
  box12112_21_gram227_run0_eq

private def box12112_21_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram227_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram227_left : Option (Grid 12) := box12112_21_gram227_leftRows.map Grid.ofRows
private theorem box12112_21_gram227_left_eq : splitChild? row12112Orientation.signs box12112_21_gram227_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram227_left := by decide +kernel

private def box12112_21_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram227_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram227_right : Option (Grid 12) := box12112_21_gram227_rightRows.map Grid.ofRows
private theorem box12112_21_gram227_right_eq : splitChild? row12112Orientation.signs box12112_21_gram227_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram227_right := by decide +kernel

private def box12112_21_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram227_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082))).map Grid.toRows)
private def box12112_21_gram228_run0 : Option (Grid 12) := box12112_21_gram228_run0Rows.map Grid.ofRows
private theorem box12112_21_gram228_run0_eq : (box12112_21_gram227_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082)) = box12112_21_gram228_run0 := by decide +kernel

private theorem box12112_21_gram228_run : box12112_21_gram227_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082) = box12112_21_gram228_run0 :=
  box12112_21_gram228_run0_eq

private def box12112_21_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram228_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram228_left : Option (Grid 12) := box12112_21_gram228_leftRows.map Grid.ofRows
private theorem box12112_21_gram228_left_eq : splitChild? row12112Orientation.signs box12112_21_gram228_run0 0 0 2 3 (31555424036841) false = box12112_21_gram228_left := by decide +kernel

private def box12112_21_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram228_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram228_right : Option (Grid 12) := box12112_21_gram228_rightRows.map Grid.ofRows
private theorem box12112_21_gram228_right_eq : splitChild? row12112Orientation.signs box12112_21_gram228_run0 0 0 2 3 (31555424036841) true = box12112_21_gram228_right := by decide +kernel

private def box12112_21_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram228_left.bind (run row12112Orientation.signs 32 0x91749164615474b2b432743274316431431054ba43b2b372b532b43242514051431054bab563b263b372b4324251405154bab563b263b372b263b37291729286b263b37286324210b276728351635062865276326532713261322130))).map Grid.toRows)
private def box12112_21_gram229_run0 : Option (Grid 12) := box12112_21_gram229_run0Rows.map Grid.ofRows
private theorem box12112_21_gram229_run0_eq : (box12112_21_gram228_left.bind (run row12112Orientation.signs 32 0x91749164615474b2b432743274316431431054ba43b2b372b532b43242514051431054bab563b263b372b4324251405154bab563b263b372b263b37291729286b263b37286324210b276728351635062865276326532713261322130)) = box12112_21_gram229_run0 := by decide +kernel

private def box12112_21_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram229_run0.bind (run row12112Orientation.signs 14 0x91749164615474b2b432743274316431431054ba43b2b372b532b432))).map Grid.toRows)
private def box12112_21_gram229_run32 : Option (Grid 12) := box12112_21_gram229_run32Rows.map Grid.ofRows
private theorem box12112_21_gram229_run32_eq : (box12112_21_gram229_run0.bind (run row12112Orientation.signs 14 0x91749164615474b2b432743274316431431054ba43b2b372b532b432)) = box12112_21_gram229_run32 := by decide +kernel

private theorem box12112_21_gram229_run : box12112_21_gram228_left.bind (run row12112Orientation.signs 46 0x91749164615474b2b432743274316431431054ba43b2b372b532b43242514051431054bab563b263b372b4324251405154bab563b263b372b263b37291729286b263b37286324210b276728351635062865276326532713261322130) = box12112_21_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x91749164615474b2b432743274316431431054ba43b2b372b532b43242514051431054bab563b263b372b4324251405154bab563b263b372b263b37291729286b263b37286324210b276728351635062865276326532713261322130 box12112_21_gram229_run0_eq (box12112_21_gram229_run32_eq)

def box12112_21_gram229 : Tree 12 := .close 46 0x91749164615474b2b432743274316431431054ba43b2b372b532b43242514051431054bab563b263b372b4324251405154bab563b263b372b263b37291729286b263b37286324210b276728351635062865276326532713261322130
private theorem box12112_21_gram229_checked : box12112_21_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram229_run (by decide +kernel)

private def box12112_21_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram228_right.bind (run row12112Orientation.signs 32 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172753271324081b263b37284919183b26393629271a25181969286b3767285a1947683728391839362815286327632753281327132613251328032603292712130))).map Grid.toRows)
private def box12112_21_gram230_run0 : Option (Grid 12) := box12112_21_gram230_run0Rows.map Grid.ofRows
private theorem box12112_21_gram230_run0_eq : (box12112_21_gram228_right.bind (run row12112Orientation.signs 32 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172753271324081b263b37284919183b26393629271a25181969286b3767285a1947683728391839362815286327632753281327132613251328032603292712130)) = box12112_21_gram230_run0 := by decide +kernel

private def box12112_21_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram230_run0.bind (run row12112Orientation.signs 18 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172))).map Grid.toRows)
private def box12112_21_gram230_run32 : Option (Grid 12) := box12112_21_gram230_run32Rows.map Grid.ofRows
private theorem box12112_21_gram230_run32_eq : (box12112_21_gram230_run0.bind (run row12112Orientation.signs 18 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172)) = box12112_21_gram230_run32 := by decide +kernel

private theorem box12112_21_gram230_run : box12112_21_gram228_right.bind (run row12112Orientation.signs 50 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172753271324081b263b37284919183b26393629271a25181969286b3767285a1947683728391839362815286327632753281327132613251328032603292712130) = box12112_21_gram230_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172753271324081b263b37284919183b26393629271a25181969286b3767285a1947683728391839362815286327632753281327132613251328032603292712130 box12112_21_gram230_run0_eq (box12112_21_gram230_run32_eq)

def box12112_21_gram230 : Tree 12 := .close 50 0xb372b3424271432174bab2634263b372b4324361a7216480431042107285b263b372a172753271324081b263b37284919183b26393629271a25181969286b3767285a1947683728391839362815286327632753281327132613251328032603292712130
private theorem box12112_21_gram230_checked : box12112_21_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram230_run (by decide +kernel)

def box12112_21_gram228 : Tree 12 := .split 7 0x7285753272857532728572835082 2 3 (31555424036841) box12112_21_gram229 box12112_21_gram230
private theorem box12112_21_gram228_checked : box12112_21_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram228_run box12112_21_gram228_left_eq box12112_21_gram228_right_eq box12112_21_gram229_checked box12112_21_gram230_checked

private def box12112_21_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram227_right.bind (run row12112Orientation.signs 22 0xa8b5a253a3b5b873b832b532a3b6a285b563b263b372b263b372b263b163b372b27676837283816353828632))).map Grid.toRows)
private def box12112_21_gram231_run0 : Option (Grid 12) := box12112_21_gram231_run0Rows.map Grid.ofRows
private theorem box12112_21_gram231_run0_eq : (box12112_21_gram227_right.bind (run row12112Orientation.signs 22 0xa8b5a253a3b5b873b832b532a3b6a285b563b263b372b263b372b263b163b372b27676837283816353828632)) = box12112_21_gram231_run0 := by decide +kernel

private theorem box12112_21_gram231_run : box12112_21_gram227_right.bind (run row12112Orientation.signs 22 0xa8b5a253a3b5b873b832b532a3b6a285b563b263b372b263b372b263b163b372b27676837283816353828632) = box12112_21_gram231_run0 :=
  box12112_21_gram231_run0_eq

private def box12112_21_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram231_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram231_left : Option (Grid 12) := box12112_21_gram231_leftRows.map Grid.ofRows
private theorem box12112_21_gram231_left_eq : splitChild? row12112Orientation.signs box12112_21_gram231_run0 0 0 2 3 (31555424036841) false = box12112_21_gram231_left := by decide +kernel

private def box12112_21_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram231_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram231_right : Option (Grid 12) := box12112_21_gram231_rightRows.map Grid.ofRows
private theorem box12112_21_gram231_right_eq : splitChild? row12112Orientation.signs box12112_21_gram231_run0 0 0 2 3 (31555424036841) true = box12112_21_gram231_right := by decide +kernel

private def box12112_21_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram231_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_21_gram232_run0 : Option (Grid 12) := box12112_21_gram232_run0Rows.map Grid.ofRows
private theorem box12112_21_gram232_run0_eq : (box12112_21_gram231_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130)) = box12112_21_gram232_run0 := by decide +kernel

private theorem box12112_21_gram232_run : box12112_21_gram231_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130) = box12112_21_gram232_run0 :=
  box12112_21_gram232_run0_eq

def box12112_21_gram232 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130
private theorem box12112_21_gram232_checked : box12112_21_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram232_run (by decide +kernel)

private def box12112_21_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram231_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_21_gram233_run0 : Option (Grid 12) := box12112_21_gram233_run0Rows.map Grid.ofRows
private theorem box12112_21_gram233_run0_eq : (box12112_21_gram231_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_21_gram233_run0 := by decide +kernel

private theorem box12112_21_gram233_run : box12112_21_gram231_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_21_gram233_run0 :=
  box12112_21_gram233_run0_eq

def box12112_21_gram233 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_21_gram233_checked : box12112_21_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram233_run (by decide +kernel)

def box12112_21_gram231 : Tree 12 := .split 22 0xa8b5a253a3b5b873b832b532a3b6a285b563b263b372b263b372b263b163b372b27676837283816353828632 2 3 (31555424036841) box12112_21_gram232 box12112_21_gram233
private theorem box12112_21_gram231_checked : box12112_21_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram231_run box12112_21_gram231_left_eq box12112_21_gram231_right_eq box12112_21_gram232_checked box12112_21_gram233_checked

def box12112_21_gram227 : Tree 12 := .split 4 0x7563865265326132 2 8 (-150695091889020) box12112_21_gram228 box12112_21_gram231
private theorem box12112_21_gram227_checked : box12112_21_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram227_run box12112_21_gram227_left_eq box12112_21_gram227_right_eq box12112_21_gram228_checked box12112_21_gram231_checked

def box12112_21_gram219 : Tree 12 := .split 4 0x7683728386526532 3 6 (-17591877666999) box12112_21_gram220 box12112_21_gram227
private theorem box12112_21_gram219_checked : box12112_21_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram219_run box12112_21_gram219_left_eq box12112_21_gram219_right_eq box12112_21_gram220_checked box12112_21_gram227_checked

private def box12112_21_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram218_right.bind (run row12112Orientation.signs 9 0x927171327285753272857521728351322130))).map Grid.toRows)
private def box12112_21_gram234_run0 : Option (Grid 12) := box12112_21_gram234_run0Rows.map Grid.ofRows
private theorem box12112_21_gram234_run0_eq : (box12112_21_gram218_right.bind (run row12112Orientation.signs 9 0x927171327285753272857521728351322130)) = box12112_21_gram234_run0 := by decide +kernel

private theorem box12112_21_gram234_run : box12112_21_gram218_right.bind (run row12112Orientation.signs 9 0x927171327285753272857521728351322130) = box12112_21_gram234_run0 :=
  box12112_21_gram234_run0_eq

private def box12112_21_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram234_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram234_left : Option (Grid 12) := box12112_21_gram234_leftRows.map Grid.ofRows
private theorem box12112_21_gram234_left_eq : splitChild? row12112Orientation.signs box12112_21_gram234_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram234_left := by decide +kernel

private def box12112_21_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram234_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram234_right : Option (Grid 12) := box12112_21_gram234_rightRows.map Grid.ofRows
private theorem box12112_21_gram234_right_eq : splitChild? row12112Orientation.signs box12112_21_gram234_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram234_right := by decide +kernel

private def box12112_21_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram234_left.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_21_gram235_run0 : Option (Grid 12) := box12112_21_gram235_run0Rows.map Grid.ofRows
private theorem box12112_21_gram235_run0_eq : (box12112_21_gram234_left.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_21_gram235_run0 := by decide +kernel

private theorem box12112_21_gram235_run : box12112_21_gram234_left.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_21_gram235_run0 :=
  box12112_21_gram235_run0_eq

private def box12112_21_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram235_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram235_left : Option (Grid 12) := box12112_21_gram235_leftRows.map Grid.ofRows
private theorem box12112_21_gram235_left_eq : splitChild? row12112Orientation.signs box12112_21_gram235_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram235_left := by decide +kernel

private def box12112_21_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram235_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram235_right : Option (Grid 12) := box12112_21_gram235_rightRows.map Grid.ofRows
private theorem box12112_21_gram235_right_eq : splitChild? row12112Orientation.signs box12112_21_gram235_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram235_right := by decide +kernel

private def box12112_21_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram235_left.bind (run row12112Orientation.signs 7 0x6321619881969183815286328132))).map Grid.toRows)
private def box12112_21_gram236_run0 : Option (Grid 12) := box12112_21_gram236_run0Rows.map Grid.ofRows
private theorem box12112_21_gram236_run0_eq : (box12112_21_gram235_left.bind (run row12112Orientation.signs 7 0x6321619881969183815286328132)) = box12112_21_gram236_run0 := by decide +kernel

private theorem box12112_21_gram236_run : box12112_21_gram235_left.bind (run row12112Orientation.signs 7 0x6321619881969183815286328132) = box12112_21_gram236_run0 :=
  box12112_21_gram236_run0_eq

def box12112_21_gram236 : Tree 12 := .close 7 0x6321619881969183815286328132
private theorem box12112_21_gram236_checked : box12112_21_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram236_run (by decide +kernel)

private theorem box12112_21_gram237_run : box12112_21_gram235_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram235_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram235_right

private def box12112_21_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram235_right 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram237_left : Option (Grid 12) := box12112_21_gram237_leftRows.map Grid.ofRows
private theorem box12112_21_gram237_left_eq : splitChild? row12112Orientation.signs box12112_21_gram235_right 0 0 2 3 (44765067725803) false = box12112_21_gram237_left := by decide +kernel

private def box12112_21_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram235_right 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram237_right : Option (Grid 12) := box12112_21_gram237_rightRows.map Grid.ofRows
private theorem box12112_21_gram237_right_eq : splitChild? row12112Orientation.signs box12112_21_gram235_right 0 0 2 3 (44765067725803) true = box12112_21_gram237_right := by decide +kernel

private def box12112_21_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram237_left.bind (run row12112Orientation.signs 32 0x864186908490648081968491408190718690908691839362906286327132703284919271907181969286728391839362906286528152863265328132713261325132703260322130))).map Grid.toRows)
private def box12112_21_gram238_run0 : Option (Grid 12) := box12112_21_gram238_run0Rows.map Grid.ofRows
private theorem box12112_21_gram238_run0_eq : (box12112_21_gram237_left.bind (run row12112Orientation.signs 32 0x864186908490648081968491408190718690908691839362906286327132703284919271907181969286728391839362906286528152863265328132713261325132703260322130)) = box12112_21_gram238_run0 := by decide +kernel

private def box12112_21_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram238_run0.bind (run row12112Orientation.signs 4 0x8641869084906480))).map Grid.toRows)
private def box12112_21_gram238_run32 : Option (Grid 12) := box12112_21_gram238_run32Rows.map Grid.ofRows
private theorem box12112_21_gram238_run32_eq : (box12112_21_gram238_run0.bind (run row12112Orientation.signs 4 0x8641869084906480)) = box12112_21_gram238_run32 := by decide +kernel

private theorem box12112_21_gram238_run : box12112_21_gram237_left.bind (run row12112Orientation.signs 36 0x864186908490648081968491408190718690908691839362906286327132703284919271907181969286728391839362906286528152863265328132713261325132703260322130) = box12112_21_gram238_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x864186908490648081968491408190718690908691839362906286327132703284919271907181969286728391839362906286528152863265328132713261325132703260322130 box12112_21_gram238_run0_eq (box12112_21_gram238_run32_eq)

def box12112_21_gram238 : Tree 12 := .close 36 0x864186908490648081968491408190718690908691839362906286327132703284919271907181969286728391839362906286528152863265328132713261325132703260322130
private theorem box12112_21_gram238_checked : box12112_21_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram238_run (by decide +kernel)

private def box12112_21_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram237_right.bind (run row12112Orientation.signs 10 0x6198819691838652815286326532813261322130))).map Grid.toRows)
private def box12112_21_gram239_run0 : Option (Grid 12) := box12112_21_gram239_run0Rows.map Grid.ofRows
private theorem box12112_21_gram239_run0_eq : (box12112_21_gram237_right.bind (run row12112Orientation.signs 10 0x6198819691838652815286326532813261322130)) = box12112_21_gram239_run0 := by decide +kernel

private theorem box12112_21_gram239_run : box12112_21_gram237_right.bind (run row12112Orientation.signs 10 0x6198819691838652815286326532813261322130) = box12112_21_gram239_run0 :=
  box12112_21_gram239_run0_eq

def box12112_21_gram239 : Tree 12 := .close 10 0x6198819691838652815286326532813261322130
private theorem box12112_21_gram239_checked : box12112_21_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram239_run (by decide +kernel)

def box12112_21_gram237 : Tree 12 := .split 0 0x0 2 3 (44765067725803) box12112_21_gram238 box12112_21_gram239
private theorem box12112_21_gram237_checked : box12112_21_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram237_run box12112_21_gram237_left_eq box12112_21_gram237_right_eq box12112_21_gram238_checked box12112_21_gram239_checked

def box12112_21_gram235 : Tree 12 := .split 3 0x867393626132 2 8 (-150695091889020) box12112_21_gram236 box12112_21_gram237
private theorem box12112_21_gram235_checked : box12112_21_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram234_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram235_run box12112_21_gram235_left_eq box12112_21_gram235_right_eq box12112_21_gram236_checked box12112_21_gram237_checked

private def box12112_21_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram234_right.bind (run row12112Orientation.signs 4 0xb165867393626132))).map Grid.toRows)
private def box12112_21_gram240_run0 : Option (Grid 12) := box12112_21_gram240_run0Rows.map Grid.ofRows
private theorem box12112_21_gram240_run0_eq : (box12112_21_gram234_right.bind (run row12112Orientation.signs 4 0xb165867393626132)) = box12112_21_gram240_run0 := by decide +kernel

private theorem box12112_21_gram240_run : box12112_21_gram234_right.bind (run row12112Orientation.signs 4 0xb165867393626132) = box12112_21_gram240_run0 :=
  box12112_21_gram240_run0_eq

private def box12112_21_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram240_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram240_left : Option (Grid 12) := box12112_21_gram240_leftRows.map Grid.ofRows
private theorem box12112_21_gram240_left_eq : splitChild? row12112Orientation.signs box12112_21_gram240_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram240_left := by decide +kernel

private def box12112_21_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram240_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram240_right : Option (Grid 12) := box12112_21_gram240_rightRows.map Grid.ofRows
private theorem box12112_21_gram240_right_eq : splitChild? row12112Orientation.signs box12112_21_gram240_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram240_right := by decide +kernel

private def box12112_21_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram240_left.bind (run row12112Orientation.signs 15 0x619881968691619881968193918386929362927192867283918386328132))).map Grid.toRows)
private def box12112_21_gram241_run0 : Option (Grid 12) := box12112_21_gram241_run0Rows.map Grid.ofRows
private theorem box12112_21_gram241_run0_eq : (box12112_21_gram240_left.bind (run row12112Orientation.signs 15 0x619881968691619881968193918386929362927192867283918386328132)) = box12112_21_gram241_run0 := by decide +kernel

private theorem box12112_21_gram241_run : box12112_21_gram240_left.bind (run row12112Orientation.signs 15 0x619881968691619881968193918386929362927192867283918386328132) = box12112_21_gram241_run0 :=
  box12112_21_gram241_run0_eq

def box12112_21_gram241 : Tree 12 := .close 15 0x619881968691619881968193918386929362927192867283918386328132
private theorem box12112_21_gram241_checked : box12112_21_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram241_run (by decide +kernel)

private def box12112_21_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram240_right.bind (run row12112Orientation.signs 4 0x7285753272857532))).map Grid.toRows)
private def box12112_21_gram242_run0 : Option (Grid 12) := box12112_21_gram242_run0Rows.map Grid.ofRows
private theorem box12112_21_gram242_run0_eq : (box12112_21_gram240_right.bind (run row12112Orientation.signs 4 0x7285753272857532)) = box12112_21_gram242_run0 := by decide +kernel

private theorem box12112_21_gram242_run : box12112_21_gram240_right.bind (run row12112Orientation.signs 4 0x7285753272857532) = box12112_21_gram242_run0 :=
  box12112_21_gram242_run0_eq

private def box12112_21_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram242_run0 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram242_left : Option (Grid 12) := box12112_21_gram242_leftRows.map Grid.ofRows
private theorem box12112_21_gram242_left_eq : splitChild? row12112Orientation.signs box12112_21_gram242_run0 0 0 2 3 (44765067725803) false = box12112_21_gram242_left := by decide +kernel

private def box12112_21_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram242_run0 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram242_right : Option (Grid 12) := box12112_21_gram242_rightRows.map Grid.ofRows
private theorem box12112_21_gram242_right_eq : splitChild? row12112Orientation.signs box12112_21_gram242_run0 0 0 2 3 (44765067725803) true = box12112_21_gram242_right := by decide +kernel

private def box12112_21_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram242_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5b563b372b172a172a251a721b263b372a172653271325132a251b276a19472839183538293627632813251322130))).map Grid.toRows)
private def box12112_21_gram243_run0 : Option (Grid 12) := box12112_21_gram243_run0Rows.map Grid.ofRows
private theorem box12112_21_gram243_run0_eq : (box12112_21_gram242_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5b563b372b172a172a251a721b263b372a172653271325132a251b276a19472839183538293627632813251322130)) = box12112_21_gram243_run0 := by decide +kernel

private theorem box12112_21_gram243_run : box12112_21_gram242_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5b563b372b172a172a251a721b263b372a172653271325132a251b276a19472839183538293627632813251322130) = box12112_21_gram243_run0 :=
  box12112_21_gram243_run0_eq

def box12112_21_gram243 : Tree 12 := .close 26 0x51baa1b7b1a5b563b372b172a172a251a721b263b372a172653271325132a251b276a19472839183538293627632813251322130
private theorem box12112_21_gram243_checked : box12112_21_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram242_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram243_run (by decide +kernel)

private def box12112_21_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram242_right.bind (run row12112Orientation.signs 23 0x86418690849064808691849140819071903180316198819691838652815286326532813271326132703260322130))).map Grid.toRows)
private def box12112_21_gram244_run0 : Option (Grid 12) := box12112_21_gram244_run0Rows.map Grid.ofRows
private theorem box12112_21_gram244_run0_eq : (box12112_21_gram242_right.bind (run row12112Orientation.signs 23 0x86418690849064808691849140819071903180316198819691838652815286326532813271326132703260322130)) = box12112_21_gram244_run0 := by decide +kernel

private theorem box12112_21_gram244_run : box12112_21_gram242_right.bind (run row12112Orientation.signs 23 0x86418690849064808691849140819071903180316198819691838652815286326532813271326132703260322130) = box12112_21_gram244_run0 :=
  box12112_21_gram244_run0_eq

def box12112_21_gram244 : Tree 12 := .close 23 0x86418690849064808691849140819071903180316198819691838652815286326532813271326132703260322130
private theorem box12112_21_gram244_checked : box12112_21_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram242_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram244_run (by decide +kernel)

def box12112_21_gram242 : Tree 12 := .split 4 0x7285753272857532 2 3 (44765067725803) box12112_21_gram243 box12112_21_gram244
private theorem box12112_21_gram242_checked : box12112_21_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram242_run box12112_21_gram242_left_eq box12112_21_gram242_right_eq box12112_21_gram243_checked box12112_21_gram244_checked

def box12112_21_gram240 : Tree 12 := .split 4 0xb165867393626132 2 8 (-150695091889020) box12112_21_gram241 box12112_21_gram242
private theorem box12112_21_gram240_checked : box12112_21_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram240_run box12112_21_gram240_left_eq box12112_21_gram240_right_eq box12112_21_gram241_checked box12112_21_gram242_checked

def box12112_21_gram234 : Tree 12 := .split 9 0x927171327285753272857521728351322130 3 6 (-17591877666999) box12112_21_gram235 box12112_21_gram240
private theorem box12112_21_gram234_checked : box12112_21_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram234_run box12112_21_gram234_left_eq box12112_21_gram234_right_eq box12112_21_gram235_checked box12112_21_gram240_checked

def box12112_21_gram218 : Tree 12 := .split 0 0x0 2 3 (38160245881322) box12112_21_gram219 box12112_21_gram234
private theorem box12112_21_gram218_checked : box12112_21_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram218_run box12112_21_gram218_left_eq box12112_21_gram218_right_eq box12112_21_gram219_checked box12112_21_gram234_checked

private def box12112_21_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram217_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_21_gram245_run0 : Option (Grid 12) := box12112_21_gram245_run0Rows.map Grid.ofRows
private theorem box12112_21_gram245_run0_eq : (box12112_21_gram217_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_21_gram245_run0 := by decide +kernel

private theorem box12112_21_gram245_run : box12112_21_gram217_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_21_gram245_run0 :=
  box12112_21_gram245_run0_eq

private def box12112_21_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram245_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram245_left : Option (Grid 12) := box12112_21_gram245_leftRows.map Grid.ofRows
private theorem box12112_21_gram245_left_eq : splitChild? row12112Orientation.signs box12112_21_gram245_run0 0 0 2 3 (38160245881322) false = box12112_21_gram245_left := by decide +kernel

private def box12112_21_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram245_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram245_right : Option (Grid 12) := box12112_21_gram245_rightRows.map Grid.ofRows
private theorem box12112_21_gram245_right_eq : splitChild? row12112Orientation.signs box12112_21_gram245_run0 0 0 2 3 (38160245881322) true = box12112_21_gram245_right := by decide +kernel

private def box12112_21_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram245_left.bind (run row12112Orientation.signs 19 0x76b3b873b372b263b372b263b372b263b37281325386b276b165768372838163863265322130))).map Grid.toRows)
private def box12112_21_gram246_run0 : Option (Grid 12) := box12112_21_gram246_run0Rows.map Grid.ofRows
private theorem box12112_21_gram246_run0_eq : (box12112_21_gram245_left.bind (run row12112Orientation.signs 19 0x76b3b873b372b263b372b263b372b263b37281325386b276b165768372838163863265322130)) = box12112_21_gram246_run0 := by decide +kernel

private theorem box12112_21_gram246_run : box12112_21_gram245_left.bind (run row12112Orientation.signs 19 0x76b3b873b372b263b372b263b372b263b37281325386b276b165768372838163863265322130) = box12112_21_gram246_run0 :=
  box12112_21_gram246_run0_eq

private def box12112_21_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram246_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram246_left : Option (Grid 12) := box12112_21_gram246_leftRows.map Grid.ofRows
private theorem box12112_21_gram246_left_eq : splitChild? row12112Orientation.signs box12112_21_gram246_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram246_left := by decide +kernel

private def box12112_21_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram246_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram246_right : Option (Grid 12) := box12112_21_gram246_rightRows.map Grid.ofRows
private theorem box12112_21_gram246_right_eq : splitChild? row12112Orientation.signs box12112_21_gram246_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram246_right := by decide +kernel

private def box12112_21_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram246_left.bind (run row12112Orientation.signs 32 0xa2b85386a8b5a265a6b3b873b263b372b832b53265325386a3b58673b263726376b3b372b532653253868673b2637263a3b676b3b37265325386b263726376b36132))).map Grid.toRows)
private def box12112_21_gram247_run0 : Option (Grid 12) := box12112_21_gram247_run0Rows.map Grid.ofRows
private theorem box12112_21_gram247_run0_eq : (box12112_21_gram246_left.bind (run row12112Orientation.signs 32 0xa2b85386a8b5a265a6b3b873b263b372b832b53265325386a3b58673b263726376b3b372b532653253868673b2637263a3b676b3b37265325386b263726376b36132)) = box12112_21_gram247_run0 := by decide +kernel

private def box12112_21_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram247_run0.bind (run row12112Orientation.signs 1 0xa2b8))).map Grid.toRows)
private def box12112_21_gram247_run32 : Option (Grid 12) := box12112_21_gram247_run32Rows.map Grid.ofRows
private theorem box12112_21_gram247_run32_eq : (box12112_21_gram247_run0.bind (run row12112Orientation.signs 1 0xa2b8)) = box12112_21_gram247_run32 := by decide +kernel

private theorem box12112_21_gram247_run : box12112_21_gram246_left.bind (run row12112Orientation.signs 33 0xa2b85386a8b5a265a6b3b873b263b372b832b53265325386a3b58673b263726376b3b372b532653253868673b2637263a3b676b3b37265325386b263726376b36132) = box12112_21_gram247_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa2b85386a8b5a265a6b3b873b263b372b832b53265325386a3b58673b263726376b3b372b532653253868673b2637263a3b676b3b37265325386b263726376b36132 box12112_21_gram247_run0_eq (box12112_21_gram247_run32_eq)

private def box12112_21_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram247_run32 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram247_left : Option (Grid 12) := box12112_21_gram247_leftRows.map Grid.ofRows
private theorem box12112_21_gram247_left_eq : splitChild? row12112Orientation.signs box12112_21_gram247_run32 0 0 2 8 (-127832457398718) false = box12112_21_gram247_left := by decide +kernel

private def box12112_21_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram247_run32 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram247_right : Option (Grid 12) := box12112_21_gram247_rightRows.map Grid.ofRows
private theorem box12112_21_gram247_right_eq : splitChild? row12112Orientation.signs box12112_21_gram247_run32 0 0 2 8 (-127832457398718) true = box12112_21_gram247_right := by decide +kernel

private def box12112_21_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram247_left.bind (run row12112Orientation.signs 11 0x51baa1b8b1a5b8735163a182b372b532b13281325132))).map Grid.toRows)
private def box12112_21_gram248_run0 : Option (Grid 12) := box12112_21_gram248_run0Rows.map Grid.ofRows
private theorem box12112_21_gram248_run0_eq : (box12112_21_gram247_left.bind (run row12112Orientation.signs 11 0x51baa1b8b1a5b8735163a182b372b532b13281325132)) = box12112_21_gram248_run0 := by decide +kernel

private theorem box12112_21_gram248_run : box12112_21_gram247_left.bind (run row12112Orientation.signs 11 0x51baa1b8b1a5b8735163a182b372b532b13281325132) = box12112_21_gram248_run0 :=
  box12112_21_gram248_run0_eq

def box12112_21_gram248 : Tree 12 := .close 11 0x51baa1b8b1a5b8735163a182b372b532b13281325132
private theorem box12112_21_gram248_checked : box12112_21_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram248_run (by decide +kernel)

private def box12112_21_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram247_right.bind (run row12112Orientation.signs 6 0x51baa1b85163a182b1328132))).map Grid.toRows)
private def box12112_21_gram249_run0 : Option (Grid 12) := box12112_21_gram249_run0Rows.map Grid.ofRows
private theorem box12112_21_gram249_run0_eq : (box12112_21_gram247_right.bind (run row12112Orientation.signs 6 0x51baa1b85163a182b1328132)) = box12112_21_gram249_run0 := by decide +kernel

private theorem box12112_21_gram249_run : box12112_21_gram247_right.bind (run row12112Orientation.signs 6 0x51baa1b85163a182b1328132) = box12112_21_gram249_run0 :=
  box12112_21_gram249_run0_eq

def box12112_21_gram249 : Tree 12 := .close 6 0x51baa1b85163a182b1328132
private theorem box12112_21_gram249_checked : box12112_21_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram249_run (by decide +kernel)

def box12112_21_gram247 : Tree 12 := .split 33 0xa2b85386a8b5a265a6b3b873b263b372b832b53265325386a3b58673b263726376b3b372b532653253868673b2637263a3b676b3b37265325386b263726376b36132 2 8 (-127832457398718) box12112_21_gram248 box12112_21_gram249
private theorem box12112_21_gram247_checked : box12112_21_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram247_run box12112_21_gram247_left_eq box12112_21_gram247_right_eq box12112_21_gram248_checked box12112_21_gram249_checked

private def box12112_21_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram246_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a152b83275326532b1325132a2b85386a8b58673b863b563b26372635163863265326132))).map Grid.toRows)
private def box12112_21_gram250_run0 : Option (Grid 12) := box12112_21_gram250_run0Rows.map Grid.ofRows
private theorem box12112_21_gram250_run0_eq : (box12112_21_gram246_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a152b83275326532b1325132a2b85386a8b58673b863b563b26372635163863265326132)) = box12112_21_gram250_run0 := by decide +kernel

private theorem box12112_21_gram250_run : box12112_21_gram246_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a152b83275326532b1325132a2b85386a8b58673b863b563b26372635163863265326132) = box12112_21_gram250_run0 :=
  box12112_21_gram250_run0_eq

def box12112_21_gram250 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a152b83275326532b1325132a2b85386a8b58673b863b563b26372635163863265326132
private theorem box12112_21_gram250_checked : box12112_21_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram250_run (by decide +kernel)

def box12112_21_gram246 : Tree 12 := .split 19 0x76b3b873b372b263b372b263b372b263b37281325386b276b165768372838163863265322130 3 6 (-17591877666999) box12112_21_gram247 box12112_21_gram250
private theorem box12112_21_gram246_checked : box12112_21_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram246_run box12112_21_gram246_left_eq box12112_21_gram246_right_eq box12112_21_gram247_checked box12112_21_gram250_checked

private def box12112_21_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram245_right.bind (run row12112Orientation.signs 4 0x7132728372632130))).map Grid.toRows)
private def box12112_21_gram251_run0 : Option (Grid 12) := box12112_21_gram251_run0Rows.map Grid.ofRows
private theorem box12112_21_gram251_run0_eq : (box12112_21_gram245_right.bind (run row12112Orientation.signs 4 0x7132728372632130)) = box12112_21_gram251_run0 := by decide +kernel

private theorem box12112_21_gram251_run : box12112_21_gram245_right.bind (run row12112Orientation.signs 4 0x7132728372632130) = box12112_21_gram251_run0 :=
  box12112_21_gram251_run0_eq

private def box12112_21_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram251_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram251_left : Option (Grid 12) := box12112_21_gram251_leftRows.map Grid.ofRows
private theorem box12112_21_gram251_left_eq : splitChild? row12112Orientation.signs box12112_21_gram251_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram251_left := by decide +kernel

private def box12112_21_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram251_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram251_right : Option (Grid 12) := box12112_21_gram251_rightRows.map Grid.ofRows
private theorem box12112_21_gram251_right_eq : splitChild? row12112Orientation.signs box12112_21_gram251_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram251_right := by decide +kernel

private def box12112_21_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram251_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768386326032))).map Grid.toRows)
private def box12112_21_gram252_run0 : Option (Grid 12) := box12112_21_gram252_run0Rows.map Grid.ofRows
private theorem box12112_21_gram252_run0_eq : (box12112_21_gram251_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768386326032)) = box12112_21_gram252_run0 := by decide +kernel

private theorem box12112_21_gram252_run : box12112_21_gram251_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b376b165768386326032) = box12112_21_gram252_run0 :=
  box12112_21_gram252_run0_eq

private def box12112_21_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram252_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram252_left : Option (Grid 12) := box12112_21_gram252_leftRows.map Grid.ofRows
private theorem box12112_21_gram252_left_eq : splitChild? row12112Orientation.signs box12112_21_gram252_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram252_left := by decide +kernel

private def box12112_21_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram252_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram252_right : Option (Grid 12) := box12112_21_gram252_rightRows.map Grid.ofRows
private theorem box12112_21_gram252_right_eq : splitChild? row12112Orientation.signs box12112_21_gram252_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram252_right := by decide +kernel

private def box12112_21_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram252_left.bind (run row12112Orientation.signs 32 0xb1a5a152b132a2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362b832b132b0329271b263b063b3729172a052653271325132503292867283b263506353825082b37286328132))).map Grid.toRows)
private def box12112_21_gram253_run0 : Option (Grid 12) := box12112_21_gram253_run0Rows.map Grid.ofRows
private theorem box12112_21_gram253_run0_eq : (box12112_21_gram252_left.bind (run row12112Orientation.signs 32 0xb1a5a152b132a2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362b832b132b0329271b263b063b3729172a052653271325132503292867283b263506353825082b37286328132)) = box12112_21_gram253_run0 := by decide +kernel

private def box12112_21_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram253_run0.bind (run row12112Orientation.signs 7 0xb1a5a152b132a2b1a251a15051ba))).map Grid.toRows)
private def box12112_21_gram253_run32 : Option (Grid 12) := box12112_21_gram253_run32Rows.map Grid.ofRows
private theorem box12112_21_gram253_run32_eq : (box12112_21_gram253_run0.bind (run row12112Orientation.signs 7 0xb1a5a152b132a2b1a251a15051ba)) = box12112_21_gram253_run32 := by decide +kernel

private theorem box12112_21_gram253_run : box12112_21_gram252_left.bind (run row12112Orientation.signs 39 0xb1a5a152b132a2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362b832b132b0329271b263b063b3729172a052653271325132503292867283b263506353825082b37286328132) = box12112_21_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a5a152b132a2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362b832b132b0329271b263b063b3729172a052653271325132503292867283b263506353825082b37286328132 box12112_21_gram253_run0_eq (box12112_21_gram253_run32_eq)

def box12112_21_gram253 : Tree 12 := .close 39 0xb1a5a152b132a2b1a251a15051baa0b8a8b5b1a5a1949183b873b563b263b3729362b832b132b0329271b263b063b3729172a052653271325132503292867283b263506353825082b37286328132
private theorem box12112_21_gram253_checked : box12112_21_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram253_run (by decide +kernel)

private def box12112_21_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram252_right.bind (run row12112Orientation.signs 24 0x51bab1a5b132a150a0b8a8b5b873b863b563b263b063b372a05265325132803250327283b263806350635382b3728632))).map Grid.toRows)
private def box12112_21_gram254_run0 : Option (Grid 12) := box12112_21_gram254_run0Rows.map Grid.ofRows
private theorem box12112_21_gram254_run0_eq : (box12112_21_gram252_right.bind (run row12112Orientation.signs 24 0x51bab1a5b132a150a0b8a8b5b873b863b563b263b063b372a05265325132803250327283b263806350635382b3728632)) = box12112_21_gram254_run0 := by decide +kernel

private theorem box12112_21_gram254_run : box12112_21_gram252_right.bind (run row12112Orientation.signs 24 0x51bab1a5b132a150a0b8a8b5b873b863b563b263b063b372a05265325132803250327283b263806350635382b3728632) = box12112_21_gram254_run0 :=
  box12112_21_gram254_run0_eq

def box12112_21_gram254 : Tree 12 := .close 24 0x51bab1a5b132a150a0b8a8b5b873b863b563b263b063b372a05265325132803250327283b263806350635382b3728632
private theorem box12112_21_gram254_checked : box12112_21_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram254_run (by decide +kernel)

def box12112_21_gram252 : Tree 12 := .split 10 0xb263b372b263b372b263b376b165768386326032 2 8 (-127832457398718) box12112_21_gram253 box12112_21_gram254
private theorem box12112_21_gram252_checked : box12112_21_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram252_run box12112_21_gram252_left_eq box12112_21_gram252_right_eq box12112_21_gram253_checked box12112_21_gram254_checked

private def box12112_21_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram251_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16581638652763265326132))).map Grid.toRows)
private def box12112_21_gram255_run0 : Option (Grid 12) := box12112_21_gram255_run0Rows.map Grid.ofRows
private theorem box12112_21_gram255_run0_eq : (box12112_21_gram251_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16581638652763265326132)) = box12112_21_gram255_run0 := by decide +kernel

private theorem box12112_21_gram255_run : box12112_21_gram251_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16581638652763265326132) = box12112_21_gram255_run0 :=
  box12112_21_gram255_run0_eq

private def box12112_21_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram255_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram255_left : Option (Grid 12) := box12112_21_gram255_leftRows.map Grid.ofRows
private theorem box12112_21_gram255_left_eq : splitChild? row12112Orientation.signs box12112_21_gram255_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram255_left := by decide +kernel

private def box12112_21_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram255_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram255_right : Option (Grid 12) := box12112_21_gram255_rightRows.map Grid.ofRows
private theorem box12112_21_gram255_right_eq : splitChild? row12112Orientation.signs box12112_21_gram255_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram255_right := by decide +kernel

private def box12112_21_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram255_left.bind (run row12112Orientation.signs 32 0x825151baa152a2b1b1a5a152b132a2b1b1a5b563b263a182b372b132a8b5a285a1949183b873b563b263b37293626532513292719286a8b57283b873b563b2635382b372b83286328132))).map Grid.toRows)
private def box12112_21_gram256_run0 : Option (Grid 12) := box12112_21_gram256_run0Rows.map Grid.ofRows
private theorem box12112_21_gram256_run0_eq : (box12112_21_gram255_left.bind (run row12112Orientation.signs 32 0x825151baa152a2b1b1a5a152b132a2b1b1a5b563b263a182b372b132a8b5a285a1949183b873b563b263b37293626532513292719286a8b57283b873b563b2635382b372b83286328132)) = box12112_21_gram256_run0 := by decide +kernel

private def box12112_21_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram256_run0.bind (run row12112Orientation.signs 5 0x825151baa152a2b1b1a5))).map Grid.toRows)
private def box12112_21_gram256_run32 : Option (Grid 12) := box12112_21_gram256_run32Rows.map Grid.ofRows
private theorem box12112_21_gram256_run32_eq : (box12112_21_gram256_run0.bind (run row12112Orientation.signs 5 0x825151baa152a2b1b1a5)) = box12112_21_gram256_run32 := by decide +kernel

private theorem box12112_21_gram256_run : box12112_21_gram255_left.bind (run row12112Orientation.signs 37 0x825151baa152a2b1b1a5a152b132a2b1b1a5b563b263a182b372b132a8b5a285a1949183b873b563b263b37293626532513292719286a8b57283b873b563b2635382b372b83286328132) = box12112_21_gram256_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x825151baa152a2b1b1a5a152b132a2b1b1a5b563b263a182b372b132a8b5a285a1949183b873b563b263b37293626532513292719286a8b57283b873b563b2635382b372b83286328132 box12112_21_gram256_run0_eq (box12112_21_gram256_run32_eq)

def box12112_21_gram256 : Tree 12 := .close 37 0x825151baa152a2b1b1a5a152b132a2b1b1a5b563b263a182b372b132a8b5a285a1949183b873b563b263b37293626532513292719286a8b57283b873b563b2635382b372b83286328132
private theorem box12112_21_gram256_checked : box12112_21_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram256_run (by decide +kernel)

private def box12112_21_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram255_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132))).map Grid.toRows)
private def box12112_21_gram257_run0 : Option (Grid 12) := box12112_21_gram257_run0Rows.map Grid.ofRows
private theorem box12112_21_gram257_run0_eq : (box12112_21_gram255_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132)) = box12112_21_gram257_run0 := by decide +kernel

private theorem box12112_21_gram257_run : box12112_21_gram255_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132) = box12112_21_gram257_run0 :=
  box12112_21_gram257_run0_eq

def box12112_21_gram257 : Tree 12 := .close 19 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b83286328132
private theorem box12112_21_gram257_checked : box12112_21_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram257_run (by decide +kernel)

def box12112_21_gram255 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b276b16581638652763265326132 2 8 (-127832457398718) box12112_21_gram256 box12112_21_gram257
private theorem box12112_21_gram255_checked : box12112_21_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram255_run box12112_21_gram255_left_eq box12112_21_gram255_right_eq box12112_21_gram256_checked box12112_21_gram257_checked

def box12112_21_gram251 : Tree 12 := .split 4 0x7132728372632130 3 6 (-17591877666999) box12112_21_gram252 box12112_21_gram255
private theorem box12112_21_gram251_checked : box12112_21_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram251_run box12112_21_gram251_left_eq box12112_21_gram251_right_eq box12112_21_gram252_checked box12112_21_gram255_checked

def box12112_21_gram245 : Tree 12 := .split 1 0x8652 2 3 (38160245881322) box12112_21_gram246 box12112_21_gram251
private theorem box12112_21_gram245_checked : box12112_21_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram245_run box12112_21_gram245_left_eq box12112_21_gram245_right_eq box12112_21_gram246_checked box12112_21_gram251_checked

def box12112_21_gram217 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-139263774643869) box12112_21_gram218 box12112_21_gram245
theorem box12112_21_gram217_checked : box12112_21_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram217_run box12112_21_gram217_left_eq box12112_21_gram217_right_eq box12112_21_gram218_checked box12112_21_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
