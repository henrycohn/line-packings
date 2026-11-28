module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram215_run : box19941_25_gram214_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram214_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram214_left

private def box19941_25_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram214_left 0 0 3 11 (-72498875745469) false).map Grid.toRows)
private def box19941_25_gram215_left : Option (Grid 12) := box19941_25_gram215_leftRows.map Grid.ofRows
private theorem box19941_25_gram215_left_eq : splitChild? row19941Orientation.signs box19941_25_gram214_left 0 0 3 11 (-72498875745469) false = box19941_25_gram215_left := by decide +kernel

private def box19941_25_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram214_left 0 0 3 11 (-72498875745469) true).map Grid.toRows)
private def box19941_25_gram215_right : Option (Grid 12) := box19941_25_gram215_rightRows.map Grid.ofRows
private theorem box19941_25_gram215_right_eq : splitChild? row19941Orientation.signs box19941_25_gram214_left 0 0 3 11 (-72498875745469) true = box19941_25_gram215_right := by decide +kernel

private theorem box19941_25_gram216_run : box19941_25_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram215_left

private def box19941_25_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram215_left 0 0 4 11 (72498875745468) false).map Grid.toRows)
private def box19941_25_gram216_left : Option (Grid 12) := box19941_25_gram216_leftRows.map Grid.ofRows
private theorem box19941_25_gram216_left_eq : splitChild? row19941Orientation.signs box19941_25_gram215_left 0 0 4 11 (72498875745468) false = box19941_25_gram216_left := by decide +kernel

private def box19941_25_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram215_left 0 0 4 11 (72498875745468) true).map Grid.toRows)
private def box19941_25_gram216_right : Option (Grid 12) := box19941_25_gram216_rightRows.map Grid.ofRows
private theorem box19941_25_gram216_right_eq : splitChild? row19941Orientation.signs box19941_25_gram215_left 0 0 4 11 (72498875745468) true = box19941_25_gram216_right := by decide +kernel

private theorem box19941_25_gram217_run : box19941_25_gram216_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram216_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram216_left

private def box19941_25_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram216_left 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram217_left : Option (Grid 12) := box19941_25_gram217_leftRows.map Grid.ofRows
private theorem box19941_25_gram217_left_eq : splitChild? row19941Orientation.signs box19941_25_gram216_left 0 0 1 11 (49816930048273) false = box19941_25_gram217_left := by decide +kernel

private def box19941_25_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram216_left 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram217_right : Option (Grid 12) := box19941_25_gram217_rightRows.map Grid.ofRows
private theorem box19941_25_gram217_right_eq : splitChild? row19941Orientation.signs box19941_25_gram216_left 0 0 1 11 (49816930048273) true = box19941_25_gram217_right := by decide +kernel

private def box19941_25_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram217_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051))).map Grid.toRows)
private def box19941_25_gram218_run0 : Option (Grid 12) := box19941_25_gram218_run0Rows.map Grid.ofRows
private theorem box19941_25_gram218_run0_eq : (box19941_25_gram217_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051)) = box19941_25_gram218_run0 := by decide +kernel

private theorem box19941_25_gram218_run : box19941_25_gram217_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051) = box19941_25_gram218_run0 :=
  box19941_25_gram218_run0_eq

private def box19941_25_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram218_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram218_left : Option (Grid 12) := box19941_25_gram218_leftRows.map Grid.ofRows
private theorem box19941_25_gram218_left_eq : splitChild? row19941Orientation.signs box19941_25_gram218_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram218_left := by decide +kernel

private def box19941_25_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram218_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram218_right : Option (Grid 12) := box19941_25_gram218_rightRows.map Grid.ofRows
private theorem box19941_25_gram218_right_eq : splitChild? row19941Orientation.signs box19941_25_gram218_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram218_right := by decide +kernel

private theorem box19941_25_gram219_run : box19941_25_gram218_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram218_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram218_left

private def box19941_25_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram218_left 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram219_left : Option (Grid 12) := box19941_25_gram219_leftRows.map Grid.ofRows
private theorem box19941_25_gram219_left_eq : splitChild? row19941Orientation.signs box19941_25_gram218_left 0 0 4 11 (49816930048273) false = box19941_25_gram219_left := by decide +kernel

private def box19941_25_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram218_left 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram219_right : Option (Grid 12) := box19941_25_gram219_rightRows.map Grid.ofRows
private theorem box19941_25_gram219_right_eq : splitChild? row19941Orientation.signs box19941_25_gram218_left 0 0 4 11 (49816930048273) true = box19941_25_gram219_right := by decide +kernel

private theorem box19941_25_gram220_run : box19941_25_gram219_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram219_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram219_left

private def box19941_25_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram219_left 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram220_left : Option (Grid 12) := box19941_25_gram220_leftRows.map Grid.ofRows
private theorem box19941_25_gram220_left_eq : splitChild? row19941Orientation.signs box19941_25_gram219_left 0 0 1 11 (38475957199675) false = box19941_25_gram220_left := by decide +kernel

private def box19941_25_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram219_left 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram220_right : Option (Grid 12) := box19941_25_gram220_rightRows.map Grid.ofRows
private theorem box19941_25_gram220_right_eq : splitChild? row19941Orientation.signs box19941_25_gram219_left 0 0 1 11 (38475957199675) true = box19941_25_gram220_right := by decide +kernel

private def box19941_25_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram220_left.bind (run row19941Orientation.signs 23 0x52b3b2535362321021535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210))).map Grid.toRows)
private def box19941_25_gram221_run0 : Option (Grid 12) := box19941_25_gram221_run0Rows.map Grid.ofRows
private theorem box19941_25_gram221_run0_eq : (box19941_25_gram220_left.bind (run row19941Orientation.signs 23 0x52b3b2535362321021535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210)) = box19941_25_gram221_run0 := by decide +kernel

private theorem box19941_25_gram221_run : box19941_25_gram220_left.bind (run row19941Orientation.signs 23 0x52b3b2535362321021535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210) = box19941_25_gram221_run0 :=
  box19941_25_gram221_run0_eq

def box19941_25_gram221 : Tree 12 := .close 23 0x52b3b2535362321021535362321021535362653221b0632032102153b052534121b0b210b05254b143b1b031b210
private theorem box19941_25_gram221_checked : box19941_25_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram221_run (by decide +kernel)

private def box19941_25_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram220_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1))).map Grid.toRows)
private def box19941_25_gram222_run0 : Option (Grid 12) := box19941_25_gram222_run0Rows.map Grid.ofRows
private theorem box19941_25_gram222_run0_eq : (box19941_25_gram220_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1)) = box19941_25_gram222_run0 := by decide +kernel

private theorem box19941_25_gram222_run : box19941_25_gram220_right.bind (run row19941Orientation.signs 5 0xb451543143b554b143b1) = box19941_25_gram222_run0 :=
  box19941_25_gram222_run0_eq

def box19941_25_gram222 : Tree 12 := .close 5 0xb451543143b554b143b1
private theorem box19941_25_gram222_checked : box19941_25_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram222_run (by decide +kernel)

def box19941_25_gram220 : Tree 12 := .split 0 0x0 1 11 (38475957199675) box19941_25_gram221 box19941_25_gram222
private theorem box19941_25_gram220_checked : box19941_25_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram220_run box19941_25_gram220_left_eq box19941_25_gram220_right_eq box19941_25_gram221_checked box19941_25_gram222_checked

private def box19941_25_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram219_right.bind (run row19941Orientation.signs 1 0x43b0))).map Grid.toRows)
private def box19941_25_gram223_run0 : Option (Grid 12) := box19941_25_gram223_run0Rows.map Grid.ofRows
private theorem box19941_25_gram223_run0_eq : (box19941_25_gram219_right.bind (run row19941Orientation.signs 1 0x43b0)) = box19941_25_gram223_run0 := by decide +kernel

private theorem box19941_25_gram223_run : box19941_25_gram219_right.bind (run row19941Orientation.signs 1 0x43b0) = box19941_25_gram223_run0 :=
  box19941_25_gram223_run0_eq

private def box19941_25_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram223_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram223_left : Option (Grid 12) := box19941_25_gram223_leftRows.map Grid.ofRows
private theorem box19941_25_gram223_left_eq : splitChild? row19941Orientation.signs box19941_25_gram223_run0 0 0 1 11 (38475957199675) false = box19941_25_gram223_left := by decide +kernel

private def box19941_25_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram223_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram223_right : Option (Grid 12) := box19941_25_gram223_rightRows.map Grid.ofRows
private theorem box19941_25_gram223_right_eq : splitChild? row19941Orientation.signs box19941_25_gram223_run0 0 0 1 11 (38475957199675) true = box19941_25_gram223_right := by decide +kernel

private def box19941_25_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram223_left.bind (run row19941Orientation.signs 32 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210))).map Grid.toRows)
private def box19941_25_gram224_run0 : Option (Grid 12) := box19941_25_gram224_run0Rows.map Grid.ofRows
private theorem box19941_25_gram224_run0_eq : (box19941_25_gram223_left.bind (run row19941Orientation.signs 32 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210)) = box19941_25_gram224_run0 := by decide +kernel

private def box19941_25_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram224_run0.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_25_gram224_run32 : Option (Grid 12) := box19941_25_gram224_run32Rows.map Grid.ofRows
private theorem box19941_25_gram224_run32_eq : (box19941_25_gram224_run0.bind (run row19941Orientation.signs 1 0xb253)) = box19941_25_gram224_run32 := by decide +kernel

private theorem box19941_25_gram224_run : box19941_25_gram223_left.bind (run row19941Orientation.signs 33 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210) = box19941_25_gram224_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210 box19941_25_gram224_run0_eq (box19941_25_gram224_run32_eq)

def box19941_25_gram224 : Tree 12 := .close 33 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210
private theorem box19941_25_gram224_checked : box19941_25_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram223_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram224_run (by decide +kernel)

private def box19941_25_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram223_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1))).map Grid.toRows)
private def box19941_25_gram225_run0 : Option (Grid 12) := box19941_25_gram225_run0Rows.map Grid.ofRows
private theorem box19941_25_gram225_run0_eq : (box19941_25_gram223_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1)) = box19941_25_gram225_run0 := by decide +kernel

private theorem box19941_25_gram225_run : box19941_25_gram223_right.bind (run row19941Orientation.signs 5 0xb541543143b554b143b1) = box19941_25_gram225_run0 :=
  box19941_25_gram225_run0_eq

def box19941_25_gram225 : Tree 12 := .close 5 0xb541543143b554b143b1
private theorem box19941_25_gram225_checked : box19941_25_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram225_run (by decide +kernel)

def box19941_25_gram223 : Tree 12 := .split 1 0x43b0 1 11 (38475957199675) box19941_25_gram224 box19941_25_gram225
private theorem box19941_25_gram223_checked : box19941_25_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram223_run box19941_25_gram223_left_eq box19941_25_gram223_right_eq box19941_25_gram224_checked box19941_25_gram225_checked

def box19941_25_gram219 : Tree 12 := .split 0 0x0 4 11 (49816930048273) box19941_25_gram220 box19941_25_gram223
private theorem box19941_25_gram219_checked : box19941_25_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram219_run box19941_25_gram219_left_eq box19941_25_gram219_right_eq box19941_25_gram220_checked box19941_25_gram223_checked

private def box19941_25_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram218_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_25_gram226_run0 : Option (Grid 12) := box19941_25_gram226_run0Rows.map Grid.ofRows
private theorem box19941_25_gram226_run0_eq : (box19941_25_gram218_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_25_gram226_run0 := by decide +kernel

private theorem box19941_25_gram226_run : box19941_25_gram218_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_25_gram226_run0 :=
  box19941_25_gram226_run0_eq

def box19941_25_gram226 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_25_gram226_checked : box19941_25_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram226_run (by decide +kernel)

def box19941_25_gram218 : Tree 12 := .split 5 0xb052b210b031b251b051 3 11 (-95180821442664) box19941_25_gram219 box19941_25_gram226
private theorem box19941_25_gram218_checked : box19941_25_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram218_run box19941_25_gram218_left_eq box19941_25_gram218_right_eq box19941_25_gram219_checked box19941_25_gram226_checked

private def box19941_25_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram217_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram227_run0 : Option (Grid 12) := box19941_25_gram227_run0Rows.map Grid.ofRows
private theorem box19941_25_gram227_run0_eq : (box19941_25_gram217_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram227_run0 := by decide +kernel

private theorem box19941_25_gram227_run : box19941_25_gram217_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram227_run0 :=
  box19941_25_gram227_run0_eq

private def box19941_25_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram227_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram227_left : Option (Grid 12) := box19941_25_gram227_leftRows.map Grid.ofRows
private theorem box19941_25_gram227_left_eq : splitChild? row19941Orientation.signs box19941_25_gram227_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram227_left := by decide +kernel

private def box19941_25_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram227_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram227_right : Option (Grid 12) := box19941_25_gram227_rightRows.map Grid.ofRows
private theorem box19941_25_gram227_right_eq : splitChild? row19941Orientation.signs box19941_25_gram227_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram227_right := by decide +kernel

private theorem box19941_25_gram228_run : box19941_25_gram227_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram227_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram227_left

private def box19941_25_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram227_left 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram228_left : Option (Grid 12) := box19941_25_gram228_leftRows.map Grid.ofRows
private theorem box19941_25_gram228_left_eq : splitChild? row19941Orientation.signs box19941_25_gram227_left 0 0 4 11 (49816930048273) false = box19941_25_gram228_left := by decide +kernel

private def box19941_25_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram227_left 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram228_right : Option (Grid 12) := box19941_25_gram228_rightRows.map Grid.ofRows
private theorem box19941_25_gram228_right_eq : splitChild? row19941Orientation.signs box19941_25_gram227_left 0 0 4 11 (49816930048273) true = box19941_25_gram228_right := by decide +kernel

private def box19941_25_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram228_left.bind (run row19941Orientation.signs 27 0x215360526532b67121306320612032102153b652605265326520b210b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1))).map Grid.toRows)
private def box19941_25_gram229_run0 : Option (Grid 12) := box19941_25_gram229_run0Rows.map Grid.ofRows
private theorem box19941_25_gram229_run0_eq : (box19941_25_gram228_left.bind (run row19941Orientation.signs 27 0x215360526532b67121306320612032102153b652605265326520b210b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1)) = box19941_25_gram229_run0 := by decide +kernel

private theorem box19941_25_gram229_run : box19941_25_gram228_left.bind (run row19941Orientation.signs 27 0x215360526532b67121306320612032102153b652605265326520b210b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1) = box19941_25_gram229_run0 :=
  box19941_25_gram229_run0_eq

private def box19941_25_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram229_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram229_left : Option (Grid 12) := box19941_25_gram229_leftRows.map Grid.ofRows
private theorem box19941_25_gram229_left_eq : splitChild? row19941Orientation.signs box19941_25_gram229_run0 0 0 1 11 (61157902896870) false = box19941_25_gram229_left := by decide +kernel

private def box19941_25_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram229_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram229_right : Option (Grid 12) := box19941_25_gram229_rightRows.map Grid.ofRows
private theorem box19941_25_gram229_right_eq : splitChild? row19941Orientation.signs box19941_25_gram229_run0 0 0 1 11 (61157902896870) true = box19941_25_gram229_right := by decide +kernel

private def box19941_25_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram229_left.bind (run row19941Orientation.signs 3 0x54b3b45343b1))).map Grid.toRows)
private def box19941_25_gram230_run0 : Option (Grid 12) := box19941_25_gram230_run0Rows.map Grid.ofRows
private theorem box19941_25_gram230_run0_eq : (box19941_25_gram229_left.bind (run row19941Orientation.signs 3 0x54b3b45343b1)) = box19941_25_gram230_run0 := by decide +kernel

private theorem box19941_25_gram230_run : box19941_25_gram229_left.bind (run row19941Orientation.signs 3 0x54b3b45343b1) = box19941_25_gram230_run0 :=
  box19941_25_gram230_run0_eq

def box19941_25_gram230 : Tree 12 := .close 3 0x54b3b45343b1
private theorem box19941_25_gram230_checked : box19941_25_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram229_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram230_run (by decide +kernel)

private def box19941_25_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram229_right.bind (run row19941Orientation.signs 18 0x653263506540653063205310605454b36052653254b143b150b140b1b03164b063203210))).map Grid.toRows)
private def box19941_25_gram231_run0 : Option (Grid 12) := box19941_25_gram231_run0Rows.map Grid.ofRows
private theorem box19941_25_gram231_run0_eq : (box19941_25_gram229_right.bind (run row19941Orientation.signs 18 0x653263506540653063205310605454b36052653254b143b150b140b1b03164b063203210)) = box19941_25_gram231_run0 := by decide +kernel

private theorem box19941_25_gram231_run : box19941_25_gram229_right.bind (run row19941Orientation.signs 18 0x653263506540653063205310605454b36052653254b143b150b140b1b03164b063203210) = box19941_25_gram231_run0 :=
  box19941_25_gram231_run0_eq

def box19941_25_gram231 : Tree 12 := .close 18 0x653263506540653063205310605454b36052653254b143b150b140b1b03164b063203210
private theorem box19941_25_gram231_checked : box19941_25_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram231_run (by decide +kernel)

def box19941_25_gram229 : Tree 12 := .split 27 0x215360526532b67121306320612032102153b652605265326520b210b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1 1 11 (61157902896870) box19941_25_gram230 box19941_25_gram231
private theorem box19941_25_gram229_checked : box19941_25_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram229_run box19941_25_gram229_left_eq box19941_25_gram229_right_eq box19941_25_gram230_checked box19941_25_gram231_checked

private def box19941_25_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram232_run0 : Option (Grid 12) := box19941_25_gram232_run0Rows.map Grid.ofRows
private theorem box19941_25_gram232_run0_eq : (box19941_25_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram232_run0 := by decide +kernel

private theorem box19941_25_gram232_run : box19941_25_gram228_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram232_run0 :=
  box19941_25_gram232_run0_eq

private def box19941_25_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram232_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram232_left : Option (Grid 12) := box19941_25_gram232_leftRows.map Grid.ofRows
private theorem box19941_25_gram232_left_eq : splitChild? row19941Orientation.signs box19941_25_gram232_run0 0 0 1 11 (61157902896870) false = box19941_25_gram232_left := by decide +kernel

private def box19941_25_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram232_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram232_right : Option (Grid 12) := box19941_25_gram232_rightRows.map Grid.ofRows
private theorem box19941_25_gram232_right_eq : splitChild? row19941Orientation.signs box19941_25_gram232_run0 0 0 1 11 (61157902896870) true = box19941_25_gram232_right := by decide +kernel

private def box19941_25_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram232_left.bind (run row19941Orientation.signs 7 0x54b3b45343b143ba43b554b1a3b1))).map Grid.toRows)
private def box19941_25_gram233_run0 : Option (Grid 12) := box19941_25_gram233_run0Rows.map Grid.ofRows
private theorem box19941_25_gram233_run0_eq : (box19941_25_gram232_left.bind (run row19941Orientation.signs 7 0x54b3b45343b143ba43b554b1a3b1)) = box19941_25_gram233_run0 := by decide +kernel

private theorem box19941_25_gram233_run : box19941_25_gram232_left.bind (run row19941Orientation.signs 7 0x54b3b45343b143ba43b554b1a3b1) = box19941_25_gram233_run0 :=
  box19941_25_gram233_run0_eq

def box19941_25_gram233 : Tree 12 := .close 7 0x54b3b45343b143ba43b554b1a3b1
private theorem box19941_25_gram233_checked : box19941_25_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram232_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram233_run (by decide +kernel)

private def box19941_25_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram232_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram234_run0 : Option (Grid 12) := box19941_25_gram234_run0Rows.map Grid.ofRows
private theorem box19941_25_gram234_run0_eq : (box19941_25_gram232_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram234_run0 := by decide +kernel

private theorem box19941_25_gram234_run : box19941_25_gram232_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram234_run0 :=
  box19941_25_gram234_run0_eq

private def box19941_25_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram234_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram234_left : Option (Grid 12) := box19941_25_gram234_leftRows.map Grid.ofRows
private theorem box19941_25_gram234_left_eq : splitChild? row19941Orientation.signs box19941_25_gram234_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram234_left := by decide +kernel

private def box19941_25_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram234_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram234_right : Option (Grid 12) := box19941_25_gram234_rightRows.map Grid.ofRows
private theorem box19941_25_gram234_right_eq : splitChild? row19941Orientation.signs box19941_25_gram234_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram234_right := by decide +kernel

private def box19941_25_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram234_left.bind (run row19941Orientation.signs 12 0x536265203210215353b1531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_25_gram235_run0 : Option (Grid 12) := box19941_25_gram235_run0Rows.map Grid.ofRows
private theorem box19941_25_gram235_run0_eq : (box19941_25_gram234_left.bind (run row19941Orientation.signs 12 0x536265203210215353b1531050b1b031b073708187b381b3)) = box19941_25_gram235_run0 := by decide +kernel

private theorem box19941_25_gram235_run : box19941_25_gram234_left.bind (run row19941Orientation.signs 12 0x536265203210215353b1531050b1b031b073708187b381b3) = box19941_25_gram235_run0 :=
  box19941_25_gram235_run0_eq

def box19941_25_gram235 : Tree 12 := .close 12 0x536265203210215353b1531050b1b031b073708187b381b3
private theorem box19941_25_gram235_checked : box19941_25_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram234_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram235_run (by decide +kernel)

private def box19941_25_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram236_run0 : Option (Grid 12) := box19941_25_gram236_run0Rows.map Grid.ofRows
private theorem box19941_25_gram236_run0_eq : (box19941_25_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram236_run0 := by decide +kernel

private theorem box19941_25_gram236_run : box19941_25_gram234_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram236_run0 :=
  box19941_25_gram236_run0_eq

def box19941_25_gram236 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram236_checked : box19941_25_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram234_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram236_run (by decide +kernel)

def box19941_25_gram234 : Tree 12 := .split 1 0xb051 3 11 (-106521794291262) box19941_25_gram235 box19941_25_gram236
private theorem box19941_25_gram234_checked : box19941_25_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram232_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram234_run box19941_25_gram234_left_eq box19941_25_gram234_right_eq box19941_25_gram235_checked box19941_25_gram236_checked

def box19941_25_gram232 : Tree 12 := .split 1 0xa1b4 1 11 (61157902896870) box19941_25_gram233 box19941_25_gram234
private theorem box19941_25_gram232_checked : box19941_25_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram232_run box19941_25_gram232_left_eq box19941_25_gram232_right_eq box19941_25_gram233_checked box19941_25_gram234_checked

def box19941_25_gram228 : Tree 12 := .split 0 0x0 4 11 (49816930048273) box19941_25_gram229 box19941_25_gram232
private theorem box19941_25_gram228_checked : box19941_25_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram227_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram228_run box19941_25_gram228_left_eq box19941_25_gram228_right_eq box19941_25_gram229_checked box19941_25_gram232_checked

private def box19941_25_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram227_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram237_run0 : Option (Grid 12) := box19941_25_gram237_run0Rows.map Grid.ofRows
private theorem box19941_25_gram237_run0_eq : (box19941_25_gram227_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram237_run0 := by decide +kernel

private theorem box19941_25_gram237_run : box19941_25_gram227_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram237_run0 :=
  box19941_25_gram237_run0_eq

def box19941_25_gram237 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram237_checked : box19941_25_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram227_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram237_run (by decide +kernel)

def box19941_25_gram227 : Tree 12 := .split 1 0xb051 3 11 (-95180821442664) box19941_25_gram228 box19941_25_gram237
private theorem box19941_25_gram227_checked : box19941_25_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram217_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram227_run box19941_25_gram227_left_eq box19941_25_gram227_right_eq box19941_25_gram228_checked box19941_25_gram237_checked

def box19941_25_gram217 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram218 box19941_25_gram227
private theorem box19941_25_gram217_checked : box19941_25_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram217_run box19941_25_gram217_left_eq box19941_25_gram217_right_eq box19941_25_gram218_checked box19941_25_gram227_checked

private theorem box19941_25_gram238_run : box19941_25_gram216_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram216_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram216_right

private def box19941_25_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram216_right 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram238_left : Option (Grid 12) := box19941_25_gram238_leftRows.map Grid.ofRows
private theorem box19941_25_gram238_left_eq : splitChild? row19941Orientation.signs box19941_25_gram216_right 0 0 4 11 (95180821442663) false = box19941_25_gram238_left := by decide +kernel

private def box19941_25_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram216_right 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram238_right : Option (Grid 12) := box19941_25_gram238_rightRows.map Grid.ofRows
private theorem box19941_25_gram238_right_eq : splitChild? row19941Orientation.signs box19941_25_gram216_right 0 0 4 11 (95180821442663) true = box19941_25_gram238_right := by decide +kernel

private theorem box19941_25_gram239_run : box19941_25_gram238_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram238_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram238_left

private def box19941_25_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram238_left 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram239_left : Option (Grid 12) := box19941_25_gram239_leftRows.map Grid.ofRows
private theorem box19941_25_gram239_left_eq : splitChild? row19941Orientation.signs box19941_25_gram238_left 0 0 1 11 (49816930048273) false = box19941_25_gram239_left := by decide +kernel

private def box19941_25_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram238_left 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram239_right : Option (Grid 12) := box19941_25_gram239_rightRows.map Grid.ofRows
private theorem box19941_25_gram239_right_eq : splitChild? row19941Orientation.signs box19941_25_gram238_left 0 0 1 11 (49816930048273) true = box19941_25_gram239_right := by decide +kernel

private def box19941_25_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram239_left.bind (run row19941Orientation.signs 8 0xb052b21043baa3b1b031a1b4b251b051))).map Grid.toRows)
private def box19941_25_gram240_run0 : Option (Grid 12) := box19941_25_gram240_run0Rows.map Grid.ofRows
private theorem box19941_25_gram240_run0_eq : (box19941_25_gram239_left.bind (run row19941Orientation.signs 8 0xb052b21043baa3b1b031a1b4b251b051)) = box19941_25_gram240_run0 := by decide +kernel

private theorem box19941_25_gram240_run : box19941_25_gram239_left.bind (run row19941Orientation.signs 8 0xb052b21043baa3b1b031a1b4b251b051) = box19941_25_gram240_run0 :=
  box19941_25_gram240_run0_eq

private def box19941_25_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram240_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram240_left : Option (Grid 12) := box19941_25_gram240_leftRows.map Grid.ofRows
private theorem box19941_25_gram240_left_eq : splitChild? row19941Orientation.signs box19941_25_gram240_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram240_left := by decide +kernel

private def box19941_25_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram240_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram240_right : Option (Grid 12) := box19941_25_gram240_rightRows.map Grid.ofRows
private theorem box19941_25_gram240_right_eq : splitChild? row19941Orientation.signs box19941_25_gram240_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram240_right := by decide +kernel

private theorem box19941_25_gram241_run : box19941_25_gram240_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram240_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram240_left

private def box19941_25_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram240_left 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram241_left : Option (Grid 12) := box19941_25_gram241_leftRows.map Grid.ofRows
private theorem box19941_25_gram241_left_eq : splitChild? row19941Orientation.signs box19941_25_gram240_left 0 0 1 11 (38475957199675) false = box19941_25_gram241_left := by decide +kernel

private def box19941_25_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram240_left 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram241_right : Option (Grid 12) := box19941_25_gram241_rightRows.map Grid.ofRows
private theorem box19941_25_gram241_right_eq : splitChild? row19941Orientation.signs box19941_25_gram240_left 0 0 1 11 (38475957199675) true = box19941_25_gram241_right := by decide +kernel

private def box19941_25_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram241_left.bind (run row19941Orientation.signs 32 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210))).map Grid.toRows)
private def box19941_25_gram242_run0 : Option (Grid 12) := box19941_25_gram242_run0Rows.map Grid.ofRows
private theorem box19941_25_gram242_run0_eq : (box19941_25_gram241_left.bind (run row19941Orientation.signs 32 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210)) = box19941_25_gram242_run0 := by decide +kernel

private def box19941_25_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram242_run0.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_25_gram242_run32 : Option (Grid 12) := box19941_25_gram242_run32Rows.map Grid.ofRows
private theorem box19941_25_gram242_run32_eq : (box19941_25_gram242_run0.bind (run row19941Orientation.signs 1 0xb253)) = box19941_25_gram242_run32 := by decide +kernel

private theorem box19941_25_gram242_run : box19941_25_gram241_left.bind (run row19941Orientation.signs 33 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210) = box19941_25_gram242_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210 box19941_25_gram242_run0_eq (box19941_25_gram242_run32_eq)

def box19941_25_gram242 : Tree 12 := .close 33 0xb2535362b352532121b03210b25321535362b052503121b03210b25321535362b052653221b063203210b2532153b05221b03210b253b05221b0b210b052b031b210
private theorem box19941_25_gram242_checked : box19941_25_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram241_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram242_run (by decide +kernel)

private def box19941_25_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram241_right.bind (run row19941Orientation.signs 13 0xb54354b1b451435153415431b31043b5b45354b143b1b051b031))).map Grid.toRows)
private def box19941_25_gram243_run0 : Option (Grid 12) := box19941_25_gram243_run0Rows.map Grid.ofRows
private theorem box19941_25_gram243_run0_eq : (box19941_25_gram241_right.bind (run row19941Orientation.signs 13 0xb54354b1b451435153415431b31043b5b45354b143b1b051b031)) = box19941_25_gram243_run0 := by decide +kernel

private theorem box19941_25_gram243_run : box19941_25_gram241_right.bind (run row19941Orientation.signs 13 0xb54354b1b451435153415431b31043b5b45354b143b1b051b031) = box19941_25_gram243_run0 :=
  box19941_25_gram243_run0_eq

def box19941_25_gram243 : Tree 12 := .close 13 0xb54354b1b451435153415431b31043b5b45354b143b1b051b031
private theorem box19941_25_gram243_checked : box19941_25_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram243_run (by decide +kernel)

def box19941_25_gram241 : Tree 12 := .split 0 0x0 1 11 (38475957199675) box19941_25_gram242 box19941_25_gram243
private theorem box19941_25_gram241_checked : box19941_25_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram241_run box19941_25_gram241_left_eq box19941_25_gram241_right_eq box19941_25_gram242_checked box19941_25_gram243_checked

private def box19941_25_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram240_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_25_gram244_run0 : Option (Grid 12) := box19941_25_gram244_run0Rows.map Grid.ofRows
private theorem box19941_25_gram244_run0_eq : (box19941_25_gram240_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_25_gram244_run0 := by decide +kernel

private theorem box19941_25_gram244_run : box19941_25_gram240_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_25_gram244_run0 :=
  box19941_25_gram244_run0_eq

def box19941_25_gram244 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_25_gram244_checked : box19941_25_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram244_run (by decide +kernel)

def box19941_25_gram240 : Tree 12 := .split 8 0xb052b21043baa3b1b031a1b4b251b051 3 11 (-95180821442664) box19941_25_gram241 box19941_25_gram244
private theorem box19941_25_gram240_checked : box19941_25_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram239_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram240_run box19941_25_gram240_left_eq box19941_25_gram240_right_eq box19941_25_gram241_checked box19941_25_gram244_checked

private def box19941_25_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram239_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_25_gram245_run0 : Option (Grid 12) := box19941_25_gram245_run0Rows.map Grid.ofRows
private theorem box19941_25_gram245_run0_eq : (box19941_25_gram239_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_25_gram245_run0 := by decide +kernel

private theorem box19941_25_gram245_run : box19941_25_gram239_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_25_gram245_run0 :=
  box19941_25_gram245_run0_eq

private def box19941_25_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram245_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram245_left : Option (Grid 12) := box19941_25_gram245_leftRows.map Grid.ofRows
private theorem box19941_25_gram245_left_eq : splitChild? row19941Orientation.signs box19941_25_gram245_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram245_left := by decide +kernel

private def box19941_25_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram245_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram245_right : Option (Grid 12) := box19941_25_gram245_rightRows.map Grid.ofRows
private theorem box19941_25_gram245_right_eq : splitChild? row19941Orientation.signs box19941_25_gram245_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram245_right := by decide +kernel

private theorem box19941_25_gram246_run : box19941_25_gram245_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram245_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram245_left

private def box19941_25_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram245_left 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram246_left : Option (Grid 12) := box19941_25_gram246_leftRows.map Grid.ofRows
private theorem box19941_25_gram246_left_eq : splitChild? row19941Orientation.signs box19941_25_gram245_left 0 0 1 11 (61157902896870) false = box19941_25_gram246_left := by decide +kernel

private def box19941_25_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram245_left 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram246_right : Option (Grid 12) := box19941_25_gram246_rightRows.map Grid.ofRows
private theorem box19941_25_gram246_right_eq : splitChild? row19941Orientation.signs box19941_25_gram245_left 0 0 1 11 (61157902896870) true = box19941_25_gram246_right := by decide +kernel

private def box19941_25_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram246_left.bind (run row19941Orientation.signs 7 0x43b554b3b45343b143ba54b1a3b1))).map Grid.toRows)
private def box19941_25_gram247_run0 : Option (Grid 12) := box19941_25_gram247_run0Rows.map Grid.ofRows
private theorem box19941_25_gram247_run0_eq : (box19941_25_gram246_left.bind (run row19941Orientation.signs 7 0x43b554b3b45343b143ba54b1a3b1)) = box19941_25_gram247_run0 := by decide +kernel

private theorem box19941_25_gram247_run : box19941_25_gram246_left.bind (run row19941Orientation.signs 7 0x43b554b3b45343b143ba54b1a3b1) = box19941_25_gram247_run0 :=
  box19941_25_gram247_run0_eq

def box19941_25_gram247 : Tree 12 := .close 7 0x43b554b3b45343b143ba54b1a3b1
private theorem box19941_25_gram247_checked : box19941_25_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram246_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram247_run (by decide +kernel)

private def box19941_25_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram246_right.bind (run row19941Orientation.signs 2 0x54b1b051))).map Grid.toRows)
private def box19941_25_gram248_run0 : Option (Grid 12) := box19941_25_gram248_run0Rows.map Grid.ofRows
private theorem box19941_25_gram248_run0_eq : (box19941_25_gram246_right.bind (run row19941Orientation.signs 2 0x54b1b051)) = box19941_25_gram248_run0 := by decide +kernel

private theorem box19941_25_gram248_run : box19941_25_gram246_right.bind (run row19941Orientation.signs 2 0x54b1b051) = box19941_25_gram248_run0 :=
  box19941_25_gram248_run0_eq

private def box19941_25_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram248_run0 0 0 3 11 (-106521794291262) false).map Grid.toRows)
private def box19941_25_gram248_left : Option (Grid 12) := box19941_25_gram248_leftRows.map Grid.ofRows
private theorem box19941_25_gram248_left_eq : splitChild? row19941Orientation.signs box19941_25_gram248_run0 0 0 3 11 (-106521794291262) false = box19941_25_gram248_left := by decide +kernel

private def box19941_25_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram248_run0 0 0 3 11 (-106521794291262) true).map Grid.toRows)
private def box19941_25_gram248_right : Option (Grid 12) := box19941_25_gram248_rightRows.map Grid.ofRows
private theorem box19941_25_gram248_right_eq : splitChild? row19941Orientation.signs box19941_25_gram248_run0 0 0 3 11 (-106521794291262) true = box19941_25_gram248_right := by decide +kernel

private def box19941_25_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram248_left.bind (run row19941Orientation.signs 20 0xb1a7a1b4b7a4745343b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731))).map Grid.toRows)
private def box19941_25_gram249_run0 : Option (Grid 12) := box19941_25_gram249_run0Rows.map Grid.ofRows
private theorem box19941_25_gram249_run0_eq : (box19941_25_gram248_left.bind (run row19941Orientation.signs 20 0xb1a7a1b4b7a4745343b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731)) = box19941_25_gram249_run0 := by decide +kernel

private theorem box19941_25_gram249_run : box19941_25_gram248_left.bind (run row19941Orientation.signs 20 0xb1a7a1b4b7a4745343b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731) = box19941_25_gram249_run0 :=
  box19941_25_gram249_run0_eq

def box19941_25_gram249 : Tree 12 := .close 20 0xb1a7a1b4b7a4745343b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731
private theorem box19941_25_gram249_checked : box19941_25_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram248_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram249_run (by decide +kernel)

private def box19941_25_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram250_run0 : Option (Grid 12) := box19941_25_gram250_run0Rows.map Grid.ofRows
private theorem box19941_25_gram250_run0_eq : (box19941_25_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram250_run0 := by decide +kernel

private theorem box19941_25_gram250_run : box19941_25_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram250_run0 :=
  box19941_25_gram250_run0_eq

def box19941_25_gram250 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram250_checked : box19941_25_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram250_run (by decide +kernel)

def box19941_25_gram248 : Tree 12 := .split 2 0x54b1b051 3 11 (-106521794291262) box19941_25_gram249 box19941_25_gram250
private theorem box19941_25_gram248_checked : box19941_25_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram246_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram248_run box19941_25_gram248_left_eq box19941_25_gram248_right_eq box19941_25_gram249_checked box19941_25_gram250_checked

def box19941_25_gram246 : Tree 12 := .split 0 0x0 1 11 (61157902896870) box19941_25_gram247 box19941_25_gram248
private theorem box19941_25_gram246_checked : box19941_25_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram246_run box19941_25_gram246_left_eq box19941_25_gram246_right_eq box19941_25_gram247_checked box19941_25_gram248_checked

private def box19941_25_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram245_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram251_run0 : Option (Grid 12) := box19941_25_gram251_run0Rows.map Grid.ofRows
private theorem box19941_25_gram251_run0_eq : (box19941_25_gram245_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram251_run0 := by decide +kernel

private theorem box19941_25_gram251_run : box19941_25_gram245_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram251_run0 :=
  box19941_25_gram251_run0_eq

def box19941_25_gram251 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram251_checked : box19941_25_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram251_run (by decide +kernel)

def box19941_25_gram245 : Tree 12 := .split 2 0xa1b4b051 3 11 (-95180821442664) box19941_25_gram246 box19941_25_gram251
private theorem box19941_25_gram245_checked : box19941_25_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram239_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram245_run box19941_25_gram245_left_eq box19941_25_gram245_right_eq box19941_25_gram246_checked box19941_25_gram251_checked

def box19941_25_gram239 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram240 box19941_25_gram245
private theorem box19941_25_gram239_checked : box19941_25_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram238_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram239_run box19941_25_gram239_left_eq box19941_25_gram239_right_eq box19941_25_gram240_checked box19941_25_gram245_checked

private theorem box19941_25_gram252_run : box19941_25_gram238_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram238_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram238_right

private def box19941_25_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram238_right 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram252_left : Option (Grid 12) := box19941_25_gram252_leftRows.map Grid.ofRows
private theorem box19941_25_gram252_left_eq : splitChild? row19941Orientation.signs box19941_25_gram238_right 0 0 1 11 (49816930048273) false = box19941_25_gram252_left := by decide +kernel

private def box19941_25_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram238_right 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram252_right : Option (Grid 12) := box19941_25_gram252_rightRows.map Grid.ofRows
private theorem box19941_25_gram252_right_eq : splitChild? row19941Orientation.signs box19941_25_gram238_right 0 0 1 11 (49816930048273) true = box19941_25_gram252_right := by decide +kernel

private def box19941_25_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram252_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b052b251))).map Grid.toRows)
private def box19941_25_gram253_run0 : Option (Grid 12) := box19941_25_gram253_run0Rows.map Grid.ofRows
private theorem box19941_25_gram253_run0_eq : (box19941_25_gram252_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b052b251)) = box19941_25_gram253_run0 := by decide +kernel

private theorem box19941_25_gram253_run : box19941_25_gram252_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b4b052b251) = box19941_25_gram253_run0 :=
  box19941_25_gram253_run0_eq

private def box19941_25_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram253_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram253_left : Option (Grid 12) := box19941_25_gram253_leftRows.map Grid.ofRows
private theorem box19941_25_gram253_left_eq : splitChild? row19941Orientation.signs box19941_25_gram253_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram253_left := by decide +kernel

private def box19941_25_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram253_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram253_right : Option (Grid 12) := box19941_25_gram253_rightRows.map Grid.ofRows
private theorem box19941_25_gram253_right_eq : splitChild? row19941Orientation.signs box19941_25_gram253_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram253_right := by decide +kernel

private theorem box19941_25_gram254_run : box19941_25_gram253_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram253_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram253_left

private def box19941_25_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram253_left 0 0 4 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram254_left : Option (Grid 12) := box19941_25_gram254_leftRows.map Grid.ofRows
private theorem box19941_25_gram254_left_eq : splitChild? row19941Orientation.signs box19941_25_gram253_left 0 0 4 11 (106521794291261) false = box19941_25_gram254_left := by decide +kernel

private def box19941_25_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram253_left 0 0 4 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram254_right : Option (Grid 12) := box19941_25_gram254_rightRows.map Grid.ofRows
private theorem box19941_25_gram254_right_eq : splitChild? row19941Orientation.signs box19941_25_gram253_left 0 0 4 11 (106521794291261) true = box19941_25_gram254_right := by decide +kernel

private def box19941_25_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram254_left.bind (run row19941Orientation.signs 10 0xb073b05270b1b210b073b05270b1b210b07370b1))).map Grid.toRows)
private def box19941_25_gram255_run0 : Option (Grid 12) := box19941_25_gram255_run0Rows.map Grid.ofRows
private theorem box19941_25_gram255_run0_eq : (box19941_25_gram254_left.bind (run row19941Orientation.signs 10 0xb073b05270b1b210b073b05270b1b210b07370b1)) = box19941_25_gram255_run0 := by decide +kernel

private theorem box19941_25_gram255_run : box19941_25_gram254_left.bind (run row19941Orientation.signs 10 0xb073b05270b1b210b073b05270b1b210b07370b1) = box19941_25_gram255_run0 :=
  box19941_25_gram255_run0_eq

private def box19941_25_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram255_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram255_left : Option (Grid 12) := box19941_25_gram255_leftRows.map Grid.ofRows
private theorem box19941_25_gram255_left_eq : splitChild? row19941Orientation.signs box19941_25_gram255_run0 0 0 1 11 (38475957199675) false = box19941_25_gram255_left := by decide +kernel

private def box19941_25_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram255_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram255_right : Option (Grid 12) := box19941_25_gram255_rightRows.map Grid.ofRows
private theorem box19941_25_gram255_right_eq : splitChild? row19941Orientation.signs box19941_25_gram255_run0 0 0 1 11 (38475957199675) true = box19941_25_gram255_right := by decide +kernel

private def box19941_25_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram255_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536221b0321021535362b052653221b0632053103210b2532153b052504121b03240b2104253b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_25_gram256_run0 : Option (Grid 12) := box19941_25_gram256_run0Rows.map Grid.ofRows
private theorem box19941_25_gram256_run0_eq : (box19941_25_gram255_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536221b0321021535362b052653221b0632053103210b2532153b052504121b03240b2104253b05254b143b140b1b031b210)) = box19941_25_gram256_run0 := by decide +kernel

private theorem box19941_25_gram256_run : box19941_25_gram255_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536221b0321021535362b052653221b0632053103210b2532153b052504121b03240b2104253b05254b143b140b1b031b210) = box19941_25_gram256_run0 :=
  box19941_25_gram256_run0_eq

def box19941_25_gram256 : Tree 12 := .close 30 0x52b3b253536232102153536221b0321021535362b052653221b0632053103210b2532153b052504121b03240b2104253b05254b143b140b1b031b210
private theorem box19941_25_gram256_checked : box19941_25_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram255_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram256_run (by decide +kernel)

private def box19941_25_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_25_gram257_run0 : Option (Grid 12) := box19941_25_gram257_run0Rows.map Grid.ofRows
private theorem box19941_25_gram257_run0_eq : (box19941_25_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_25_gram257_run0 := by decide +kernel

private theorem box19941_25_gram257_run : box19941_25_gram255_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_25_gram257_run0 :=
  box19941_25_gram257_run0_eq

def box19941_25_gram257 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_25_gram257_checked : box19941_25_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram255_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram257_run (by decide +kernel)

def box19941_25_gram255 : Tree 12 := .split 10 0xb073b05270b1b210b073b05270b1b210b07370b1 1 11 (38475957199675) box19941_25_gram256 box19941_25_gram257
private theorem box19941_25_gram255_checked : box19941_25_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram255_run box19941_25_gram255_left_eq box19941_25_gram255_right_eq box19941_25_gram256_checked box19941_25_gram257_checked

private def box19941_25_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram254_right.bind (run row19941Orientation.signs 5 0x6571612071b3b7a1a1b4))).map Grid.toRows)
private def box19941_25_gram258_run0 : Option (Grid 12) := box19941_25_gram258_run0Rows.map Grid.ofRows
private theorem box19941_25_gram258_run0_eq : (box19941_25_gram254_right.bind (run row19941Orientation.signs 5 0x6571612071b3b7a1a1b4)) = box19941_25_gram258_run0 := by decide +kernel

private theorem box19941_25_gram258_run : box19941_25_gram254_right.bind (run row19941Orientation.signs 5 0x6571612071b3b7a1a1b4) = box19941_25_gram258_run0 :=
  box19941_25_gram258_run0_eq

private def box19941_25_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram258_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram258_left : Option (Grid 12) := box19941_25_gram258_leftRows.map Grid.ofRows
private theorem box19941_25_gram258_left_eq : splitChild? row19941Orientation.signs box19941_25_gram258_run0 0 0 1 11 (38475957199675) false = box19941_25_gram258_left := by decide +kernel

private def box19941_25_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram258_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram258_right : Option (Grid 12) := box19941_25_gram258_rightRows.map Grid.ofRows
private theorem box19941_25_gram258_right_eq : splitChild? row19941Orientation.signs box19941_25_gram258_run0 0 0 1 11 (38475957199675) true = box19941_25_gram258_right := by decide +kernel

private def box19941_25_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram258_left.bind (run row19941Orientation.signs 16 0x536253415431321043b521535362653221b0324053b4425354b143b140b1b031))).map Grid.toRows)
private def box19941_25_gram259_run0 : Option (Grid 12) := box19941_25_gram259_run0Rows.map Grid.ofRows
private theorem box19941_25_gram259_run0_eq : (box19941_25_gram258_left.bind (run row19941Orientation.signs 16 0x536253415431321043b521535362653221b0324053b4425354b143b140b1b031)) = box19941_25_gram259_run0 := by decide +kernel

private theorem box19941_25_gram259_run : box19941_25_gram258_left.bind (run row19941Orientation.signs 16 0x536253415431321043b521535362653221b0324053b4425354b143b140b1b031) = box19941_25_gram259_run0 :=
  box19941_25_gram259_run0_eq

def box19941_25_gram259 : Tree 12 := .close 16 0x536253415431321043b521535362653221b0324053b4425354b143b140b1b031
private theorem box19941_25_gram259_checked : box19941_25_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram258_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram259_run (by decide +kernel)

private def box19941_25_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram258_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_25_gram260_run0 : Option (Grid 12) := box19941_25_gram260_run0Rows.map Grid.ofRows
private theorem box19941_25_gram260_run0_eq : (box19941_25_gram258_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_25_gram260_run0 := by decide +kernel

private theorem box19941_25_gram260_run : box19941_25_gram258_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_25_gram260_run0 :=
  box19941_25_gram260_run0_eq

def box19941_25_gram260 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_25_gram260_checked : box19941_25_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram260_run (by decide +kernel)

def box19941_25_gram258 : Tree 12 := .split 5 0x6571612071b3b7a1a1b4 1 11 (38475957199675) box19941_25_gram259 box19941_25_gram260
private theorem box19941_25_gram258_checked : box19941_25_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram254_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram258_run box19941_25_gram258_left_eq box19941_25_gram258_right_eq box19941_25_gram259_checked box19941_25_gram260_checked

def box19941_25_gram254 : Tree 12 := .split 0 0x0 4 11 (106521794291261) box19941_25_gram255 box19941_25_gram258
private theorem box19941_25_gram254_checked : box19941_25_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram253_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram254_run box19941_25_gram254_left_eq box19941_25_gram254_right_eq box19941_25_gram255_checked box19941_25_gram258_checked

private def box19941_25_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram253_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_25_gram261_run0 : Option (Grid 12) := box19941_25_gram261_run0Rows.map Grid.ofRows
private theorem box19941_25_gram261_run0_eq : (box19941_25_gram253_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_25_gram261_run0 := by decide +kernel

private theorem box19941_25_gram261_run : box19941_25_gram253_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_25_gram261_run0 :=
  box19941_25_gram261_run0_eq

def box19941_25_gram261 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_25_gram261_checked : box19941_25_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram261_run (by decide +kernel)

def box19941_25_gram253 : Tree 12 := .split 6 0x43b774b1b7a1a1b4b052b251 3 11 (-95180821442664) box19941_25_gram254 box19941_25_gram261
private theorem box19941_25_gram253_checked : box19941_25_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram252_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram253_run box19941_25_gram253_left_eq box19941_25_gram253_right_eq box19941_25_gram254_checked box19941_25_gram261_checked

private def box19941_25_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram252_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram262_run0 : Option (Grid 12) := box19941_25_gram262_run0Rows.map Grid.ofRows
private theorem box19941_25_gram262_run0_eq : (box19941_25_gram252_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram262_run0 := by decide +kernel

private theorem box19941_25_gram262_run : box19941_25_gram252_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram262_run0 :=
  box19941_25_gram262_run0_eq

private def box19941_25_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram262_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram262_left : Option (Grid 12) := box19941_25_gram262_leftRows.map Grid.ofRows
private theorem box19941_25_gram262_left_eq : splitChild? row19941Orientation.signs box19941_25_gram262_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram262_left := by decide +kernel

private def box19941_25_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram262_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram262_right : Option (Grid 12) := box19941_25_gram262_rightRows.map Grid.ofRows
private theorem box19941_25_gram262_right_eq : splitChild? row19941Orientation.signs box19941_25_gram262_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram262_right := by decide +kernel

private def box19941_25_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram262_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_25_gram263_run0 : Option (Grid 12) := box19941_25_gram263_run0Rows.map Grid.ofRows
private theorem box19941_25_gram263_run0_eq : (box19941_25_gram262_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_25_gram263_run0 := by decide +kernel

private theorem box19941_25_gram263_run : box19941_25_gram262_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_25_gram263_run0 :=
  box19941_25_gram263_run0_eq

private def box19941_25_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram263_run0 0 0 4 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram263_left : Option (Grid 12) := box19941_25_gram263_leftRows.map Grid.ofRows
private theorem box19941_25_gram263_left_eq : splitChild? row19941Orientation.signs box19941_25_gram263_run0 0 0 4 11 (106521794291261) false = box19941_25_gram263_left := by decide +kernel

private def box19941_25_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram263_run0 0 0 4 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram263_right : Option (Grid 12) := box19941_25_gram263_rightRows.map Grid.ofRows
private theorem box19941_25_gram263_right_eq : splitChild? row19941Orientation.signs box19941_25_gram263_run0 0 0 4 11 (106521794291261) true = box19941_25_gram263_right := by decide +kernel

private def box19941_25_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram263_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram264_run0 : Option (Grid 12) := box19941_25_gram264_run0Rows.map Grid.ofRows
private theorem box19941_25_gram264_run0_eq : (box19941_25_gram263_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram264_run0 := by decide +kernel

private theorem box19941_25_gram264_run : box19941_25_gram263_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram264_run0 :=
  box19941_25_gram264_run0_eq

private def box19941_25_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram264_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram264_left : Option (Grid 12) := box19941_25_gram264_leftRows.map Grid.ofRows
private theorem box19941_25_gram264_left_eq : splitChild? row19941Orientation.signs box19941_25_gram264_run0 0 0 1 11 (61157902896870) false = box19941_25_gram264_left := by decide +kernel

private def box19941_25_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram264_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram264_right : Option (Grid 12) := box19941_25_gram264_rightRows.map Grid.ofRows
private theorem box19941_25_gram264_right_eq : splitChild? row19941Orientation.signs box19941_25_gram264_run0 0 0 1 11 (61157902896870) true = box19941_25_gram264_right := by decide +kernel

private def box19941_25_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram264_left.bind (run row19941Orientation.signs 6 0x10b550b4b07354b170b1b7a1))).map Grid.toRows)
private def box19941_25_gram265_run0 : Option (Grid 12) := box19941_25_gram265_run0Rows.map Grid.ofRows
private theorem box19941_25_gram265_run0_eq : (box19941_25_gram264_left.bind (run row19941Orientation.signs 6 0x10b550b4b07354b170b1b7a1)) = box19941_25_gram265_run0 := by decide +kernel

private theorem box19941_25_gram265_run : box19941_25_gram264_left.bind (run row19941Orientation.signs 6 0x10b550b4b07354b170b1b7a1) = box19941_25_gram265_run0 :=
  box19941_25_gram265_run0_eq

def box19941_25_gram265 : Tree 12 := .close 6 0x10b550b4b07354b170b1b7a1
private theorem box19941_25_gram265_checked : box19941_25_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram265_run (by decide +kernel)

private def box19941_25_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram264_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_25_gram266_run0 : Option (Grid 12) := box19941_25_gram266_run0Rows.map Grid.ofRows
private theorem box19941_25_gram266_run0_eq : (box19941_25_gram264_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051)) = box19941_25_gram266_run0 := by decide +kernel

private theorem box19941_25_gram266_run : box19941_25_gram264_right.bind (run row19941Orientation.signs 5 0xb07370b1b7a1a1b4b051) = box19941_25_gram266_run0 :=
  box19941_25_gram266_run0_eq

def box19941_25_gram266 : Tree 12 := .close 5 0xb07370b1b7a1a1b4b051
private theorem box19941_25_gram266_checked : box19941_25_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram266_run (by decide +kernel)

def box19941_25_gram264 : Tree 12 := .split 1 0xa1b4 1 11 (61157902896870) box19941_25_gram265 box19941_25_gram266
private theorem box19941_25_gram264_checked : box19941_25_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram263_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram264_run box19941_25_gram264_left_eq box19941_25_gram264_right_eq box19941_25_gram265_checked box19941_25_gram266_checked

private def box19941_25_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram263_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_25_gram267_run0 : Option (Grid 12) := box19941_25_gram267_run0Rows.map Grid.ofRows
private theorem box19941_25_gram267_run0_eq : (box19941_25_gram263_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1)) = box19941_25_gram267_run0 := by decide +kernel

private theorem box19941_25_gram267_run : box19941_25_gram263_right.bind (run row19941Orientation.signs 7 0x71b575b474b1b7a174baa1b454b1) = box19941_25_gram267_run0 :=
  box19941_25_gram267_run0_eq

def box19941_25_gram267 : Tree 12 := .close 7 0x71b575b474b1b7a174baa1b454b1
private theorem box19941_25_gram267_checked : box19941_25_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram267_run (by decide +kernel)

def box19941_25_gram263 : Tree 12 := .split 1 0xb731 4 11 (106521794291261) box19941_25_gram264 box19941_25_gram267
private theorem box19941_25_gram263_checked : box19941_25_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram262_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram263_run box19941_25_gram263_left_eq box19941_25_gram263_right_eq box19941_25_gram264_checked box19941_25_gram267_checked

private def box19941_25_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram268_run0 : Option (Grid 12) := box19941_25_gram268_run0Rows.map Grid.ofRows
private theorem box19941_25_gram268_run0_eq : (box19941_25_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram268_run0 := by decide +kernel

private theorem box19941_25_gram268_run : box19941_25_gram262_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram268_run0 :=
  box19941_25_gram268_run0_eq

def box19941_25_gram268 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram268_checked : box19941_25_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram262_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram268_run (by decide +kernel)

def box19941_25_gram262 : Tree 12 := .split 1 0xb051 3 11 (-95180821442664) box19941_25_gram263 box19941_25_gram268
private theorem box19941_25_gram262_checked : box19941_25_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram252_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram262_run box19941_25_gram262_left_eq box19941_25_gram262_right_eq box19941_25_gram263_checked box19941_25_gram268_checked

def box19941_25_gram252 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram253 box19941_25_gram262
private theorem box19941_25_gram252_checked : box19941_25_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram238_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram252_run box19941_25_gram252_left_eq box19941_25_gram252_right_eq box19941_25_gram253_checked box19941_25_gram262_checked

def box19941_25_gram238 : Tree 12 := .split 0 0x0 4 11 (95180821442663) box19941_25_gram239 box19941_25_gram252
private theorem box19941_25_gram238_checked : box19941_25_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram238_run box19941_25_gram238_left_eq box19941_25_gram238_right_eq box19941_25_gram239_checked box19941_25_gram252_checked

def box19941_25_gram216 : Tree 12 := .split 0 0x0 4 11 (72498875745468) box19941_25_gram217 box19941_25_gram238
private theorem box19941_25_gram216_checked : box19941_25_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram216_run box19941_25_gram216_left_eq box19941_25_gram216_right_eq box19941_25_gram217_checked box19941_25_gram238_checked

private def box19941_25_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram215_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_25_gram269_run0 : Option (Grid 12) := box19941_25_gram269_run0Rows.map Grid.ofRows
private theorem box19941_25_gram269_run0_eq : (box19941_25_gram215_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_25_gram269_run0 := by decide +kernel

private theorem box19941_25_gram269_run : box19941_25_gram215_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_25_gram269_run0 :=
  box19941_25_gram269_run0_eq

def box19941_25_gram269 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_25_gram269_checked : box19941_25_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram215_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram269_run (by decide +kernel)

def box19941_25_gram215 : Tree 12 := .split 0 0x0 3 11 (-72498875745469) box19941_25_gram216 box19941_25_gram269
theorem box19941_25_gram215_checked : box19941_25_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram215_run box19941_25_gram215_left_eq box19941_25_gram215_right_eq box19941_25_gram216_checked box19941_25_gram269_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
