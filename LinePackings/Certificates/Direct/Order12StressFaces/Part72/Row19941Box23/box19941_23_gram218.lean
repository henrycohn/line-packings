module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram218_run : box19941_23_gram217_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram217_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram217_left

private def box19941_23_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram217_left 0 0 4 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram218_left : Option (Grid 12) := box19941_23_gram218_leftRows.map Grid.ofRows
private theorem box19941_23_gram218_left_eq : splitChild? row19941Orientation.signs box19941_23_gram217_left 0 0 4 11 (71586646132273) false = box19941_23_gram218_left := by decide +kernel

private def box19941_23_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram217_left 0 0 4 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram218_right : Option (Grid 12) := box19941_23_gram218_rightRows.map Grid.ofRows
private theorem box19941_23_gram218_right_eq : splitChild? row19941Orientation.signs box19941_23_gram217_left 0 0 4 11 (71586646132273) true = box19941_23_gram218_right := by decide +kernel

private theorem box19941_23_gram219_run : box19941_23_gram218_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram218_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram218_left

private def box19941_23_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram218_left 0 0 1 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram219_left : Option (Grid 12) := box19941_23_gram219_leftRows.map Grid.ofRows
private theorem box19941_23_gram219_left_eq : splitChild? row19941Orientation.signs box19941_23_gram218_left 0 0 1 11 (48814234817367) false = box19941_23_gram219_left := by decide +kernel

private def box19941_23_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram218_left 0 0 1 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram219_right : Option (Grid 12) := box19941_23_gram219_rightRows.map Grid.ofRows
private theorem box19941_23_gram219_right_eq : splitChild? row19941Orientation.signs box19941_23_gram218_left 0 0 1 11 (48814234817367) true = box19941_23_gram219_right := by decide +kernel

private def box19941_23_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram219_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051))).map Grid.toRows)
private def box19941_23_gram220_run0 : Option (Grid 12) := box19941_23_gram220_run0Rows.map Grid.ofRows
private theorem box19941_23_gram220_run0_eq : (box19941_23_gram219_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051)) = box19941_23_gram220_run0 := by decide +kernel

private theorem box19941_23_gram220_run : box19941_23_gram219_left.bind (run row19941Orientation.signs 5 0xb052b210b031b251b051) = box19941_23_gram220_run0 :=
  box19941_23_gram220_run0_eq

private def box19941_23_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_run0 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram220_left : Option (Grid 12) := box19941_23_gram220_leftRows.map Grid.ofRows
private theorem box19941_23_gram220_left_eq : splitChild? row19941Orientation.signs box19941_23_gram220_run0 0 0 4 11 (48814234817367) false = box19941_23_gram220_left := by decide +kernel

private def box19941_23_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_run0 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram220_right : Option (Grid 12) := box19941_23_gram220_rightRows.map Grid.ofRows
private theorem box19941_23_gram220_right_eq : splitChild? row19941Orientation.signs box19941_23_gram220_run0 0 0 4 11 (48814234817367) true = box19941_23_gram220_right := by decide +kernel

private theorem box19941_23_gram221_run : box19941_23_gram220_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram220_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram220_left

private def box19941_23_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_left 0 0 3 11 (-96386809930200) false).map Grid.toRows)
private def box19941_23_gram221_left : Option (Grid 12) := box19941_23_gram221_leftRows.map Grid.ofRows
private theorem box19941_23_gram221_left_eq : splitChild? row19941Orientation.signs box19941_23_gram220_left 0 0 3 11 (-96386809930200) false = box19941_23_gram221_left := by decide +kernel

private def box19941_23_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_left 0 0 3 11 (-96386809930200) true).map Grid.toRows)
private def box19941_23_gram221_right : Option (Grid 12) := box19941_23_gram221_rightRows.map Grid.ofRows
private theorem box19941_23_gram221_right_eq : splitChild? row19941Orientation.signs box19941_23_gram220_left 0 0 3 11 (-96386809930200) true = box19941_23_gram221_right := by decide +kernel

private theorem box19941_23_gram222_run : box19941_23_gram221_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram221_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram221_left

private def box19941_23_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram221_left 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram222_left : Option (Grid 12) := box19941_23_gram222_leftRows.map Grid.ofRows
private theorem box19941_23_gram222_left_eq : splitChild? row19941Orientation.signs box19941_23_gram221_left 0 0 1 11 (37428029159914) false = box19941_23_gram222_left := by decide +kernel

private def box19941_23_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram221_left 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram222_right : Option (Grid 12) := box19941_23_gram222_rightRows.map Grid.ofRows
private theorem box19941_23_gram222_right_eq : splitChild? row19941Orientation.signs box19941_23_gram221_left 0 0 1 11 (37428029159914) true = box19941_23_gram222_right := by decide +kernel

private def box19941_23_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram222_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210))).map Grid.toRows)
private def box19941_23_gram223_run0 : Option (Grid 12) := box19941_23_gram223_run0Rows.map Grid.ofRows
private theorem box19941_23_gram223_run0_eq : (box19941_23_gram222_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210)) = box19941_23_gram223_run0 := by decide +kernel

private theorem box19941_23_gram223_run : box19941_23_gram222_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210) = box19941_23_gram223_run0 :=
  box19941_23_gram223_run0_eq

def box19941_23_gram223 : Tree 12 := .close 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210
private theorem box19941_23_gram223_checked : box19941_23_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram222_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram223_run (by decide +kernel)

private def box19941_23_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram222_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_23_gram224_run0 : Option (Grid 12) := box19941_23_gram224_run0Rows.map Grid.ofRows
private theorem box19941_23_gram224_run0_eq : (box19941_23_gram222_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_23_gram224_run0 := by decide +kernel

private theorem box19941_23_gram224_run : box19941_23_gram222_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_23_gram224_run0 :=
  box19941_23_gram224_run0_eq

def box19941_23_gram224 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_23_gram224_checked : box19941_23_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram222_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram224_run (by decide +kernel)

def box19941_23_gram222 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram223 box19941_23_gram224
private theorem box19941_23_gram222_checked : box19941_23_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram221_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram222_run box19941_23_gram222_left_eq box19941_23_gram222_right_eq box19941_23_gram223_checked box19941_23_gram224_checked

private def box19941_23_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_23_gram225_run0 : Option (Grid 12) := box19941_23_gram225_run0Rows.map Grid.ofRows
private theorem box19941_23_gram225_run0_eq : (box19941_23_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_23_gram225_run0 := by decide +kernel

private theorem box19941_23_gram225_run : box19941_23_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_23_gram225_run0 :=
  box19941_23_gram225_run0_eq

def box19941_23_gram225 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_23_gram225_checked : box19941_23_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram225_run (by decide +kernel)

def box19941_23_gram221 : Tree 12 := .split 0 0x0 3 11 (-96386809930200) box19941_23_gram222 box19941_23_gram225
private theorem box19941_23_gram221_checked : box19941_23_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram220_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram221_run box19941_23_gram221_left_eq box19941_23_gram221_right_eq box19941_23_gram222_checked box19941_23_gram225_checked

private theorem box19941_23_gram226_run : box19941_23_gram220_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram220_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram220_right

private def box19941_23_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_right 0 0 3 11 (-96386809930200) false).map Grid.toRows)
private def box19941_23_gram226_left : Option (Grid 12) := box19941_23_gram226_leftRows.map Grid.ofRows
private theorem box19941_23_gram226_left_eq : splitChild? row19941Orientation.signs box19941_23_gram220_right 0 0 3 11 (-96386809930200) false = box19941_23_gram226_left := by decide +kernel

private def box19941_23_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram220_right 0 0 3 11 (-96386809930200) true).map Grid.toRows)
private def box19941_23_gram226_right : Option (Grid 12) := box19941_23_gram226_rightRows.map Grid.ofRows
private theorem box19941_23_gram226_right_eq : splitChild? row19941Orientation.signs box19941_23_gram220_right 0 0 3 11 (-96386809930200) true = box19941_23_gram226_right := by decide +kernel

private theorem box19941_23_gram227_run : box19941_23_gram226_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram226_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram226_left

private def box19941_23_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram226_left 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram227_left : Option (Grid 12) := box19941_23_gram227_leftRows.map Grid.ofRows
private theorem box19941_23_gram227_left_eq : splitChild? row19941Orientation.signs box19941_23_gram226_left 0 0 4 11 (60200440474820) false = box19941_23_gram227_left := by decide +kernel

private def box19941_23_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram226_left 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram227_right : Option (Grid 12) := box19941_23_gram227_rightRows.map Grid.ofRows
private theorem box19941_23_gram227_right_eq : splitChild? row19941Orientation.signs box19941_23_gram226_left 0 0 4 11 (60200440474820) true = box19941_23_gram227_right := by decide +kernel

private theorem box19941_23_gram228_run : box19941_23_gram227_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram227_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram227_left

private def box19941_23_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram227_left 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram228_left : Option (Grid 12) := box19941_23_gram228_leftRows.map Grid.ofRows
private theorem box19941_23_gram228_left_eq : splitChild? row19941Orientation.signs box19941_23_gram227_left 0 0 1 11 (37428029159914) false = box19941_23_gram228_left := by decide +kernel

private def box19941_23_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram227_left 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram228_right : Option (Grid 12) := box19941_23_gram228_rightRows.map Grid.ofRows
private theorem box19941_23_gram228_right_eq : splitChild? row19941Orientation.signs box19941_23_gram227_left 0 0 1 11 (37428029159914) true = box19941_23_gram228_right := by decide +kernel

private def box19941_23_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram228_left.bind (run row19941Orientation.signs 19 0x52b3b2535362321021535362321021536532534121b06320b052605254b143b150b1b031b210))).map Grid.toRows)
private def box19941_23_gram229_run0 : Option (Grid 12) := box19941_23_gram229_run0Rows.map Grid.ofRows
private theorem box19941_23_gram229_run0_eq : (box19941_23_gram228_left.bind (run row19941Orientation.signs 19 0x52b3b2535362321021535362321021536532534121b06320b052605254b143b150b1b031b210)) = box19941_23_gram229_run0 := by decide +kernel

private theorem box19941_23_gram229_run : box19941_23_gram228_left.bind (run row19941Orientation.signs 19 0x52b3b2535362321021535362321021536532534121b06320b052605254b143b150b1b031b210) = box19941_23_gram229_run0 :=
  box19941_23_gram229_run0_eq

def box19941_23_gram229 : Tree 12 := .close 19 0x52b3b2535362321021535362321021536532534121b06320b052605254b143b150b1b031b210
private theorem box19941_23_gram229_checked : box19941_23_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram229_run (by decide +kernel)

private def box19941_23_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram228_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_23_gram230_run0 : Option (Grid 12) := box19941_23_gram230_run0Rows.map Grid.ofRows
private theorem box19941_23_gram230_run0_eq : (box19941_23_gram228_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_23_gram230_run0 := by decide +kernel

private theorem box19941_23_gram230_run : box19941_23_gram228_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_23_gram230_run0 :=
  box19941_23_gram230_run0_eq

def box19941_23_gram230 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_23_gram230_checked : box19941_23_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram230_run (by decide +kernel)

def box19941_23_gram228 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram229 box19941_23_gram230
private theorem box19941_23_gram228_checked : box19941_23_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram227_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram228_run box19941_23_gram228_left_eq box19941_23_gram228_right_eq box19941_23_gram229_checked box19941_23_gram230_checked

private theorem box19941_23_gram231_run : box19941_23_gram227_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram227_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram227_right

private def box19941_23_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram227_right 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram231_left : Option (Grid 12) := box19941_23_gram231_leftRows.map Grid.ofRows
private theorem box19941_23_gram231_left_eq : splitChild? row19941Orientation.signs box19941_23_gram227_right 0 0 1 11 (37428029159914) false = box19941_23_gram231_left := by decide +kernel

private def box19941_23_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram227_right 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram231_right : Option (Grid 12) := box19941_23_gram231_rightRows.map Grid.ofRows
private theorem box19941_23_gram231_right_eq : splitChild? row19941Orientation.signs box19941_23_gram227_right 0 0 1 11 (37428029159914) true = box19941_23_gram231_right := by decide +kernel

private def box19941_23_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram231_left.bind (run row19941Orientation.signs 16 0x52b3b2535362321021535362653221b063203210b05221b0b253b052b031b210))).map Grid.toRows)
private def box19941_23_gram232_run0 : Option (Grid 12) := box19941_23_gram232_run0Rows.map Grid.ofRows
private theorem box19941_23_gram232_run0_eq : (box19941_23_gram231_left.bind (run row19941Orientation.signs 16 0x52b3b2535362321021535362653221b063203210b05221b0b253b052b031b210)) = box19941_23_gram232_run0 := by decide +kernel

private theorem box19941_23_gram232_run : box19941_23_gram231_left.bind (run row19941Orientation.signs 16 0x52b3b2535362321021535362653221b063203210b05221b0b253b052b031b210) = box19941_23_gram232_run0 :=
  box19941_23_gram232_run0_eq

def box19941_23_gram232 : Tree 12 := .close 16 0x52b3b2535362321021535362653221b063203210b05221b0b253b052b031b210
private theorem box19941_23_gram232_checked : box19941_23_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram231_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram232_run (by decide +kernel)

private def box19941_23_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram231_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_23_gram233_run0 : Option (Grid 12) := box19941_23_gram233_run0Rows.map Grid.ofRows
private theorem box19941_23_gram233_run0_eq : (box19941_23_gram231_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_23_gram233_run0 := by decide +kernel

private theorem box19941_23_gram233_run : box19941_23_gram231_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_23_gram233_run0 :=
  box19941_23_gram233_run0_eq

def box19941_23_gram233 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_23_gram233_checked : box19941_23_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram231_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram233_run (by decide +kernel)

def box19941_23_gram231 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram232 box19941_23_gram233
private theorem box19941_23_gram231_checked : box19941_23_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram227_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram231_run box19941_23_gram231_left_eq box19941_23_gram231_right_eq box19941_23_gram232_checked box19941_23_gram233_checked

def box19941_23_gram227 : Tree 12 := .split 0 0x0 4 11 (60200440474820) box19941_23_gram228 box19941_23_gram231
private theorem box19941_23_gram227_checked : box19941_23_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram226_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram227_run box19941_23_gram227_left_eq box19941_23_gram227_right_eq box19941_23_gram228_checked box19941_23_gram231_checked

private def box19941_23_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram226_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_23_gram234_run0 : Option (Grid 12) := box19941_23_gram234_run0Rows.map Grid.ofRows
private theorem box19941_23_gram234_run0_eq : (box19941_23_gram226_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_23_gram234_run0 := by decide +kernel

private theorem box19941_23_gram234_run : box19941_23_gram226_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_23_gram234_run0 :=
  box19941_23_gram234_run0_eq

def box19941_23_gram234 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_23_gram234_checked : box19941_23_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram234_run (by decide +kernel)

def box19941_23_gram226 : Tree 12 := .split 0 0x0 3 11 (-96386809930200) box19941_23_gram227 box19941_23_gram234
private theorem box19941_23_gram226_checked : box19941_23_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram220_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram226_run box19941_23_gram226_left_eq box19941_23_gram226_right_eq box19941_23_gram227_checked box19941_23_gram234_checked

def box19941_23_gram220 : Tree 12 := .split 5 0xb052b210b031b251b051 4 11 (48814234817367) box19941_23_gram221 box19941_23_gram226
private theorem box19941_23_gram220_checked : box19941_23_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram220_run box19941_23_gram220_left_eq box19941_23_gram220_right_eq box19941_23_gram221_checked box19941_23_gram226_checked

private def box19941_23_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram219_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_23_gram235_run0 : Option (Grid 12) := box19941_23_gram235_run0Rows.map Grid.ofRows
private theorem box19941_23_gram235_run0_eq : (box19941_23_gram219_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_23_gram235_run0 := by decide +kernel

private theorem box19941_23_gram235_run : box19941_23_gram219_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_23_gram235_run0 :=
  box19941_23_gram235_run0_eq

private def box19941_23_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram235_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram235_left : Option (Grid 12) := box19941_23_gram235_leftRows.map Grid.ofRows
private theorem box19941_23_gram235_left_eq : splitChild? row19941Orientation.signs box19941_23_gram235_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram235_left := by decide +kernel

private def box19941_23_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram235_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram235_right : Option (Grid 12) := box19941_23_gram235_rightRows.map Grid.ofRows
private theorem box19941_23_gram235_right_eq : splitChild? row19941Orientation.signs box19941_23_gram235_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram235_right := by decide +kernel

private theorem box19941_23_gram236_run : box19941_23_gram235_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram235_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram235_left

private def box19941_23_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram235_left 0 0 4 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram236_left : Option (Grid 12) := box19941_23_gram236_leftRows.map Grid.ofRows
private theorem box19941_23_gram236_left_eq : splitChild? row19941Orientation.signs box19941_23_gram235_left 0 0 4 11 (48814234817367) false = box19941_23_gram236_left := by decide +kernel

private def box19941_23_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram235_left 0 0 4 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram236_right : Option (Grid 12) := box19941_23_gram236_rightRows.map Grid.ofRows
private theorem box19941_23_gram236_right_eq : splitChild? row19941Orientation.signs box19941_23_gram235_left 0 0 4 11 (48814234817367) true = box19941_23_gram236_right := by decide +kernel

private def box19941_23_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram236_left.bind (run row19941Orientation.signs 14 0xb031b130b05454b3b45340b153415431b03143b5b04343b143ba54b1))).map Grid.toRows)
private def box19941_23_gram237_run0 : Option (Grid 12) := box19941_23_gram237_run0Rows.map Grid.ofRows
private theorem box19941_23_gram237_run0_eq : (box19941_23_gram236_left.bind (run row19941Orientation.signs 14 0xb031b130b05454b3b45340b153415431b03143b5b04343b143ba54b1)) = box19941_23_gram237_run0 := by decide +kernel

private theorem box19941_23_gram237_run : box19941_23_gram236_left.bind (run row19941Orientation.signs 14 0xb031b130b05454b3b45340b153415431b03143b5b04343b143ba54b1) = box19941_23_gram237_run0 :=
  box19941_23_gram237_run0_eq

def box19941_23_gram237 : Tree 12 := .close 14 0xb031b130b05454b3b45340b153415431b03143b5b04343b143ba54b1
private theorem box19941_23_gram237_checked : box19941_23_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram236_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram237_run (by decide +kernel)

private def box19941_23_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram236_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram238_run0 : Option (Grid 12) := box19941_23_gram238_run0Rows.map Grid.ofRows
private theorem box19941_23_gram238_run0_eq : (box19941_23_gram236_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram238_run0 := by decide +kernel

private theorem box19941_23_gram238_run : box19941_23_gram236_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram238_run0 :=
  box19941_23_gram238_run0_eq

private def box19941_23_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram238_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram238_left : Option (Grid 12) := box19941_23_gram238_leftRows.map Grid.ofRows
private theorem box19941_23_gram238_left_eq : splitChild? row19941Orientation.signs box19941_23_gram238_run0 0 0 1 11 (60200440474820) false = box19941_23_gram238_left := by decide +kernel

private def box19941_23_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram238_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram238_right : Option (Grid 12) := box19941_23_gram238_rightRows.map Grid.ofRows
private theorem box19941_23_gram238_right_eq : splitChild? row19941Orientation.signs box19941_23_gram238_run0 0 0 1 11 (60200440474820) true = box19941_23_gram238_right := by decide +kernel

private def box19941_23_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram238_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1))).map Grid.toRows)
private def box19941_23_gram239_run0 : Option (Grid 12) := box19941_23_gram239_run0Rows.map Grid.ofRows
private theorem box19941_23_gram239_run0_eq : (box19941_23_gram238_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1)) = box19941_23_gram239_run0 := by decide +kernel

private theorem box19941_23_gram239_run : box19941_23_gram238_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1) = box19941_23_gram239_run0 :=
  box19941_23_gram239_run0_eq

def box19941_23_gram239 : Tree 12 := .close 6 0xb43143ba43b554b1a3b153b1
private theorem box19941_23_gram239_checked : box19941_23_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram239_run (by decide +kernel)

private theorem box19941_23_gram240_run : box19941_23_gram238_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram238_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram238_right

private def box19941_23_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram238_right 0 0 4 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram240_left : Option (Grid 12) := box19941_23_gram240_leftRows.map Grid.ofRows
private theorem box19941_23_gram240_left_eq : splitChild? row19941Orientation.signs box19941_23_gram238_right 0 0 4 11 (60200440474820) false = box19941_23_gram240_left := by decide +kernel

private def box19941_23_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram238_right 0 0 4 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram240_right : Option (Grid 12) := box19941_23_gram240_rightRows.map Grid.ofRows
private theorem box19941_23_gram240_right_eq : splitChild? row19941Orientation.signs box19941_23_gram238_right 0 0 4 11 (60200440474820) true = box19941_23_gram240_right := by decide +kernel

private def box19941_23_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram240_left.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1))).map Grid.toRows)
private def box19941_23_gram241_run0 : Option (Grid 12) := box19941_23_gram241_run0Rows.map Grid.ofRows
private theorem box19941_23_gram241_run0_eq : (box19941_23_gram240_left.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1)) = box19941_23_gram241_run0 := by decide +kernel

private theorem box19941_23_gram241_run : box19941_23_gram240_left.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1) = box19941_23_gram241_run0 :=
  box19941_23_gram241_run0_eq

def box19941_23_gram241 : Tree 12 := .close 4 0x54b343b143ba54b1
private theorem box19941_23_gram241_checked : box19941_23_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram240_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram241_run (by decide +kernel)

private def box19941_23_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram240_right.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1))).map Grid.toRows)
private def box19941_23_gram242_run0 : Option (Grid 12) := box19941_23_gram242_run0Rows.map Grid.ofRows
private theorem box19941_23_gram242_run0_eq : (box19941_23_gram240_right.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1)) = box19941_23_gram242_run0 := by decide +kernel

private theorem box19941_23_gram242_run : box19941_23_gram240_right.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1) = box19941_23_gram242_run0 :=
  box19941_23_gram242_run0_eq

def box19941_23_gram242 : Tree 12 := .close 6 0x54b343b143baa3b1a1b454b1
private theorem box19941_23_gram242_checked : box19941_23_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram242_run (by decide +kernel)

def box19941_23_gram240 : Tree 12 := .split 0 0x0 4 11 (60200440474820) box19941_23_gram241 box19941_23_gram242
private theorem box19941_23_gram240_checked : box19941_23_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram238_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram240_run box19941_23_gram240_left_eq box19941_23_gram240_right_eq box19941_23_gram241_checked box19941_23_gram242_checked

def box19941_23_gram238 : Tree 12 := .split 1 0xa1b4 1 11 (60200440474820) box19941_23_gram239 box19941_23_gram240
private theorem box19941_23_gram238_checked : box19941_23_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram236_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram238_run box19941_23_gram238_left_eq box19941_23_gram238_right_eq box19941_23_gram239_checked box19941_23_gram240_checked

def box19941_23_gram236 : Tree 12 := .split 0 0x0 4 11 (48814234817367) box19941_23_gram237 box19941_23_gram238
private theorem box19941_23_gram236_checked : box19941_23_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram235_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram236_run box19941_23_gram236_left_eq box19941_23_gram236_right_eq box19941_23_gram237_checked box19941_23_gram238_checked

private def box19941_23_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram235_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_23_gram243_run0 : Option (Grid 12) := box19941_23_gram243_run0Rows.map Grid.ofRows
private theorem box19941_23_gram243_run0_eq : (box19941_23_gram235_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_23_gram243_run0 := by decide +kernel

private theorem box19941_23_gram243_run : box19941_23_gram235_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_23_gram243_run0 :=
  box19941_23_gram243_run0_eq

def box19941_23_gram243 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_23_gram243_checked : box19941_23_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram243_run (by decide +kernel)

def box19941_23_gram235 : Tree 12 := .split 1 0xb051 3 11 (-94359057447180) box19941_23_gram236 box19941_23_gram243
private theorem box19941_23_gram235_checked : box19941_23_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram235_run box19941_23_gram235_left_eq box19941_23_gram235_right_eq box19941_23_gram236_checked box19941_23_gram243_checked

def box19941_23_gram219 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram220 box19941_23_gram235
private theorem box19941_23_gram219_checked : box19941_23_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram219_run box19941_23_gram219_left_eq box19941_23_gram219_right_eq box19941_23_gram220_checked box19941_23_gram235_checked

private theorem box19941_23_gram244_run : box19941_23_gram218_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram218_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram218_right

private def box19941_23_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram218_right 0 0 1 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram244_left : Option (Grid 12) := box19941_23_gram244_leftRows.map Grid.ofRows
private theorem box19941_23_gram244_left_eq : splitChild? row19941Orientation.signs box19941_23_gram218_right 0 0 1 11 (48814234817367) false = box19941_23_gram244_left := by decide +kernel

private def box19941_23_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram218_right 0 0 1 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram244_right : Option (Grid 12) := box19941_23_gram244_rightRows.map Grid.ofRows
private theorem box19941_23_gram244_right_eq : splitChild? row19941Orientation.signs box19941_23_gram218_right 0 0 1 11 (48814234817367) true = box19941_23_gram244_right := by decide +kernel

private def box19941_23_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram244_left.bind (run row19941Orientation.signs 5 0xb052b210b031b051b231))).map Grid.toRows)
private def box19941_23_gram245_run0 : Option (Grid 12) := box19941_23_gram245_run0Rows.map Grid.ofRows
private theorem box19941_23_gram245_run0_eq : (box19941_23_gram244_left.bind (run row19941Orientation.signs 5 0xb052b210b031b051b231)) = box19941_23_gram245_run0 := by decide +kernel

private theorem box19941_23_gram245_run : box19941_23_gram244_left.bind (run row19941Orientation.signs 5 0xb052b210b031b051b231) = box19941_23_gram245_run0 :=
  box19941_23_gram245_run0_eq

private def box19941_23_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram245_run0 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram245_left : Option (Grid 12) := box19941_23_gram245_leftRows.map Grid.ofRows
private theorem box19941_23_gram245_left_eq : splitChild? row19941Orientation.signs box19941_23_gram245_run0 0 0 4 11 (94359057447178) false = box19941_23_gram245_left := by decide +kernel

private def box19941_23_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram245_run0 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram245_right : Option (Grid 12) := box19941_23_gram245_rightRows.map Grid.ofRows
private theorem box19941_23_gram245_right_eq : splitChild? row19941Orientation.signs box19941_23_gram245_run0 0 0 4 11 (94359057447178) true = box19941_23_gram245_right := by decide +kernel

private theorem box19941_23_gram246_run : box19941_23_gram245_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram245_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram245_left

private def box19941_23_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram245_left 0 0 3 11 (-96386809930200) false).map Grid.toRows)
private def box19941_23_gram246_left : Option (Grid 12) := box19941_23_gram246_leftRows.map Grid.ofRows
private theorem box19941_23_gram246_left_eq : splitChild? row19941Orientation.signs box19941_23_gram245_left 0 0 3 11 (-96386809930200) false = box19941_23_gram246_left := by decide +kernel

private def box19941_23_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram245_left 0 0 3 11 (-96386809930200) true).map Grid.toRows)
private def box19941_23_gram246_right : Option (Grid 12) := box19941_23_gram246_rightRows.map Grid.ofRows
private theorem box19941_23_gram246_right_eq : splitChild? row19941Orientation.signs box19941_23_gram245_left 0 0 3 11 (-96386809930200) true = box19941_23_gram246_right := by decide +kernel

private theorem box19941_23_gram247_run : box19941_23_gram246_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram246_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram246_left

private def box19941_23_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram246_left 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram247_left : Option (Grid 12) := box19941_23_gram247_leftRows.map Grid.ofRows
private theorem box19941_23_gram247_left_eq : splitChild? row19941Orientation.signs box19941_23_gram246_left 0 0 1 11 (37428029159914) false = box19941_23_gram247_left := by decide +kernel

private def box19941_23_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram246_left 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram247_right : Option (Grid 12) := box19941_23_gram247_rightRows.map Grid.ofRows
private theorem box19941_23_gram247_right_eq : splitChild? row19941Orientation.signs box19941_23_gram246_left 0 0 1 11 (37428029159914) true = box19941_23_gram247_right := by decide +kernel

private def box19941_23_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram247_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210))).map Grid.toRows)
private def box19941_23_gram248_run0 : Option (Grid 12) := box19941_23_gram248_run0Rows.map Grid.ofRows
private theorem box19941_23_gram248_run0_eq : (box19941_23_gram247_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210)) = box19941_23_gram248_run0 := by decide +kernel

private theorem box19941_23_gram248_run : box19941_23_gram247_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210) = box19941_23_gram248_run0 :=
  box19941_23_gram248_run0_eq

def box19941_23_gram248 : Tree 12 := .close 19 0x52b3b253536232102153536221b03210b052653221b065206320b253b052605250b1b031b210
private theorem box19941_23_gram248_checked : box19941_23_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram247_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram248_run (by decide +kernel)

private def box19941_23_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram247_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_23_gram249_run0 : Option (Grid 12) := box19941_23_gram249_run0Rows.map Grid.ofRows
private theorem box19941_23_gram249_run0_eq : (box19941_23_gram247_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_23_gram249_run0 := by decide +kernel

private theorem box19941_23_gram249_run : box19941_23_gram247_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_23_gram249_run0 :=
  box19941_23_gram249_run0_eq

def box19941_23_gram249 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_23_gram249_checked : box19941_23_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram249_run (by decide +kernel)

def box19941_23_gram247 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram248 box19941_23_gram249
private theorem box19941_23_gram247_checked : box19941_23_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram246_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram247_run box19941_23_gram247_left_eq box19941_23_gram247_right_eq box19941_23_gram248_checked box19941_23_gram249_checked

private def box19941_23_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram246_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_23_gram250_run0 : Option (Grid 12) := box19941_23_gram250_run0Rows.map Grid.ofRows
private theorem box19941_23_gram250_run0_eq : (box19941_23_gram246_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_23_gram250_run0 := by decide +kernel

private theorem box19941_23_gram250_run : box19941_23_gram246_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_23_gram250_run0 :=
  box19941_23_gram250_run0_eq

def box19941_23_gram250 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_23_gram250_checked : box19941_23_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram246_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram250_run (by decide +kernel)

def box19941_23_gram246 : Tree 12 := .split 0 0x0 3 11 (-96386809930200) box19941_23_gram247 box19941_23_gram250
private theorem box19941_23_gram246_checked : box19941_23_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram246_run box19941_23_gram246_left_eq box19941_23_gram246_right_eq box19941_23_gram247_checked box19941_23_gram250_checked

private def box19941_23_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram245_right.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_23_gram251_run0 : Option (Grid 12) := box19941_23_gram251_run0Rows.map Grid.ofRows
private theorem box19941_23_gram251_run0_eq : (box19941_23_gram245_right.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b454b1)) = box19941_23_gram251_run0 := by decide +kernel

private theorem box19941_23_gram251_run : box19941_23_gram245_right.bind (run row19941Orientation.signs 5 0x43b774b1b7a1a1b454b1) = box19941_23_gram251_run0 :=
  box19941_23_gram251_run0_eq

private def box19941_23_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram251_run0 0 0 3 11 (-96386809930200) false).map Grid.toRows)
private def box19941_23_gram251_left : Option (Grid 12) := box19941_23_gram251_leftRows.map Grid.ofRows
private theorem box19941_23_gram251_left_eq : splitChild? row19941Orientation.signs box19941_23_gram251_run0 0 0 3 11 (-96386809930200) false = box19941_23_gram251_left := by decide +kernel

private def box19941_23_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram251_run0 0 0 3 11 (-96386809930200) true).map Grid.toRows)
private def box19941_23_gram251_right : Option (Grid 12) := box19941_23_gram251_rightRows.map Grid.ofRows
private theorem box19941_23_gram251_right_eq : splitChild? row19941Orientation.signs box19941_23_gram251_run0 0 0 3 11 (-96386809930200) true = box19941_23_gram251_right := by decide +kernel

private def box19941_23_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram251_left.bind (run row19941Orientation.signs 6 0x63206052504140b154b343b1))).map Grid.toRows)
private def box19941_23_gram252_run0 : Option (Grid 12) := box19941_23_gram252_run0Rows.map Grid.ofRows
private theorem box19941_23_gram252_run0_eq : (box19941_23_gram251_left.bind (run row19941Orientation.signs 6 0x63206052504140b154b343b1)) = box19941_23_gram252_run0 := by decide +kernel

private theorem box19941_23_gram252_run : box19941_23_gram251_left.bind (run row19941Orientation.signs 6 0x63206052504140b154b343b1) = box19941_23_gram252_run0 :=
  box19941_23_gram252_run0_eq

private def box19941_23_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram252_run0 0 0 4 11 (105745263104631) false).map Grid.toRows)
private def box19941_23_gram252_left : Option (Grid 12) := box19941_23_gram252_leftRows.map Grid.ofRows
private theorem box19941_23_gram252_left_eq : splitChild? row19941Orientation.signs box19941_23_gram252_run0 0 0 4 11 (105745263104631) false = box19941_23_gram252_left := by decide +kernel

private def box19941_23_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram252_run0 0 0 4 11 (105745263104631) true).map Grid.toRows)
private def box19941_23_gram252_right : Option (Grid 12) := box19941_23_gram252_rightRows.map Grid.ofRows
private theorem box19941_23_gram252_right_eq : splitChild? row19941Orientation.signs box19941_23_gram252_run0 0 0 4 11 (105745263104631) true = box19941_23_gram252_right := by decide +kernel

private theorem box19941_23_gram253_run : box19941_23_gram252_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram252_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram252_left

private def box19941_23_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram252_left 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram253_left : Option (Grid 12) := box19941_23_gram253_leftRows.map Grid.ofRows
private theorem box19941_23_gram253_left_eq : splitChild? row19941Orientation.signs box19941_23_gram252_left 0 0 1 11 (37428029159914) false = box19941_23_gram253_left := by decide +kernel

private def box19941_23_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram252_left 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram253_right : Option (Grid 12) := box19941_23_gram253_rightRows.map Grid.ofRows
private theorem box19941_23_gram253_right_eq : splitChild? row19941Orientation.signs box19941_23_gram252_left 0 0 1 11 (37428029159914) true = box19941_23_gram253_right := by decide +kernel

private def box19941_23_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram253_left.bind (run row19941Orientation.signs 22 0x52b3b2535362321021535362653221b053103210b2532153504121b0324042b5b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_23_gram254_run0 : Option (Grid 12) := box19941_23_gram254_run0Rows.map Grid.ofRows
private theorem box19941_23_gram254_run0_eq : (box19941_23_gram253_left.bind (run row19941Orientation.signs 22 0x52b3b2535362321021535362653221b053103210b2532153504121b0324042b5b05254b143b140b1b031b210)) = box19941_23_gram254_run0 := by decide +kernel

private theorem box19941_23_gram254_run : box19941_23_gram253_left.bind (run row19941Orientation.signs 22 0x52b3b2535362321021535362653221b053103210b2532153504121b0324042b5b05254b143b140b1b031b210) = box19941_23_gram254_run0 :=
  box19941_23_gram254_run0_eq

def box19941_23_gram254 : Tree 12 := .close 22 0x52b3b2535362321021535362653221b053103210b2532153504121b0324042b5b05254b143b140b1b031b210
private theorem box19941_23_gram254_checked : box19941_23_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram254_run (by decide +kernel)

private def box19941_23_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram253_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_23_gram255_run0 : Option (Grid 12) := box19941_23_gram255_run0Rows.map Grid.ofRows
private theorem box19941_23_gram255_run0_eq : (box19941_23_gram253_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_23_gram255_run0 := by decide +kernel

private theorem box19941_23_gram255_run : box19941_23_gram253_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_23_gram255_run0 :=
  box19941_23_gram255_run0_eq

def box19941_23_gram255 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_23_gram255_checked : box19941_23_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram255_run (by decide +kernel)

def box19941_23_gram253 : Tree 12 := .split 0 0x0 1 11 (37428029159914) box19941_23_gram254 box19941_23_gram255
private theorem box19941_23_gram253_checked : box19941_23_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram252_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram253_run box19941_23_gram253_left_eq box19941_23_gram253_right_eq box19941_23_gram254_checked box19941_23_gram255_checked

private def box19941_23_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram252_right.bind (run row19941Orientation.signs 6 0x324043b542b554b343b140b1))).map Grid.toRows)
private def box19941_23_gram256_run0 : Option (Grid 12) := box19941_23_gram256_run0Rows.map Grid.ofRows
private theorem box19941_23_gram256_run0_eq : (box19941_23_gram252_right.bind (run row19941Orientation.signs 6 0x324043b542b554b343b140b1)) = box19941_23_gram256_run0 := by decide +kernel

private theorem box19941_23_gram256_run : box19941_23_gram252_right.bind (run row19941Orientation.signs 6 0x324043b542b554b343b140b1) = box19941_23_gram256_run0 :=
  box19941_23_gram256_run0_eq

private def box19941_23_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram256_run0 0 0 1 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram256_left : Option (Grid 12) := box19941_23_gram256_leftRows.map Grid.ofRows
private theorem box19941_23_gram256_left_eq : splitChild? row19941Orientation.signs box19941_23_gram256_run0 0 0 1 11 (37428029159914) false = box19941_23_gram256_left := by decide +kernel

private def box19941_23_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram256_run0 0 0 1 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram256_right : Option (Grid 12) := box19941_23_gram256_rightRows.map Grid.ofRows
private theorem box19941_23_gram256_right_eq : splitChild? row19941Orientation.signs box19941_23_gram256_run0 0 0 1 11 (37428029159914) true = box19941_23_gram256_right := by decide +kernel

private def box19941_23_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram256_left.bind (run row19941Orientation.signs 9 0x43b5536265323240425354b143b140b1b031))).map Grid.toRows)
private def box19941_23_gram257_run0 : Option (Grid 12) := box19941_23_gram257_run0Rows.map Grid.ofRows
private theorem box19941_23_gram257_run0_eq : (box19941_23_gram256_left.bind (run row19941Orientation.signs 9 0x43b5536265323240425354b143b140b1b031)) = box19941_23_gram257_run0 := by decide +kernel

private theorem box19941_23_gram257_run : box19941_23_gram256_left.bind (run row19941Orientation.signs 9 0x43b5536265323240425354b143b140b1b031) = box19941_23_gram257_run0 :=
  box19941_23_gram257_run0_eq

def box19941_23_gram257 : Tree 12 := .close 9 0x43b5536265323240425354b143b140b1b031
private theorem box19941_23_gram257_checked : box19941_23_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram256_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram257_run (by decide +kernel)

private def box19941_23_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram256_right.bind (run row19941Orientation.signs 2 0xb45354b1))).map Grid.toRows)
private def box19941_23_gram258_run0 : Option (Grid 12) := box19941_23_gram258_run0Rows.map Grid.ofRows
private theorem box19941_23_gram258_run0_eq : (box19941_23_gram256_right.bind (run row19941Orientation.signs 2 0xb45354b1)) = box19941_23_gram258_run0 := by decide +kernel

private theorem box19941_23_gram258_run : box19941_23_gram256_right.bind (run row19941Orientation.signs 2 0xb45354b1) = box19941_23_gram258_run0 :=
  box19941_23_gram258_run0_eq

def box19941_23_gram258 : Tree 12 := .close 2 0xb45354b1
private theorem box19941_23_gram258_checked : box19941_23_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram256_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram258_run (by decide +kernel)

def box19941_23_gram256 : Tree 12 := .split 6 0x324043b542b554b343b140b1 1 11 (37428029159914) box19941_23_gram257 box19941_23_gram258
private theorem box19941_23_gram256_checked : box19941_23_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram252_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram256_run box19941_23_gram256_left_eq box19941_23_gram256_right_eq box19941_23_gram257_checked box19941_23_gram258_checked

def box19941_23_gram252 : Tree 12 := .split 6 0x63206052504140b154b343b1 4 11 (105745263104631) box19941_23_gram253 box19941_23_gram256
private theorem box19941_23_gram252_checked : box19941_23_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram252_run box19941_23_gram252_left_eq box19941_23_gram252_right_eq box19941_23_gram253_checked box19941_23_gram256_checked

private def box19941_23_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram251_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_23_gram259_run0 : Option (Grid 12) := box19941_23_gram259_run0Rows.map Grid.ofRows
private theorem box19941_23_gram259_run0_eq : (box19941_23_gram251_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_23_gram259_run0 := by decide +kernel

private theorem box19941_23_gram259_run : box19941_23_gram251_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_23_gram259_run0 :=
  box19941_23_gram259_run0_eq

def box19941_23_gram259 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_23_gram259_checked : box19941_23_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram259_run (by decide +kernel)

def box19941_23_gram251 : Tree 12 := .split 5 0x43b774b1b7a1a1b454b1 3 11 (-96386809930200) box19941_23_gram252 box19941_23_gram259
private theorem box19941_23_gram251_checked : box19941_23_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram245_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram251_run box19941_23_gram251_left_eq box19941_23_gram251_right_eq box19941_23_gram252_checked box19941_23_gram259_checked

def box19941_23_gram245 : Tree 12 := .split 5 0xb052b210b031b051b231 4 11 (94359057447178) box19941_23_gram246 box19941_23_gram251
private theorem box19941_23_gram245_checked : box19941_23_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram245_run box19941_23_gram245_left_eq box19941_23_gram245_right_eq box19941_23_gram246_checked box19941_23_gram251_checked

private def box19941_23_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram244_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_23_gram260_run0 : Option (Grid 12) := box19941_23_gram260_run0Rows.map Grid.ofRows
private theorem box19941_23_gram260_run0_eq : (box19941_23_gram244_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_23_gram260_run0 := by decide +kernel

private theorem box19941_23_gram260_run : box19941_23_gram244_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_23_gram260_run0 :=
  box19941_23_gram260_run0_eq

private def box19941_23_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram260_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram260_left : Option (Grid 12) := box19941_23_gram260_leftRows.map Grid.ofRows
private theorem box19941_23_gram260_left_eq : splitChild? row19941Orientation.signs box19941_23_gram260_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram260_left := by decide +kernel

private def box19941_23_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram260_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram260_right : Option (Grid 12) := box19941_23_gram260_rightRows.map Grid.ofRows
private theorem box19941_23_gram260_right_eq : splitChild? row19941Orientation.signs box19941_23_gram260_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram260_right := by decide +kernel

private theorem box19941_23_gram261_run : box19941_23_gram260_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram260_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram260_left

private def box19941_23_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram260_left 0 0 4 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram261_left : Option (Grid 12) := box19941_23_gram261_leftRows.map Grid.ofRows
private theorem box19941_23_gram261_left_eq : splitChild? row19941Orientation.signs box19941_23_gram260_left 0 0 4 11 (94359057447178) false = box19941_23_gram261_left := by decide +kernel

private def box19941_23_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram260_left 0 0 4 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram261_right : Option (Grid 12) := box19941_23_gram261_rightRows.map Grid.ofRows
private theorem box19941_23_gram261_right_eq : splitChild? row19941Orientation.signs box19941_23_gram260_left 0 0 4 11 (94359057447178) true = box19941_23_gram261_right := by decide +kernel

private def box19941_23_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram262_run0 : Option (Grid 12) := box19941_23_gram262_run0Rows.map Grid.ofRows
private theorem box19941_23_gram262_run0_eq : (box19941_23_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram262_run0 := by decide +kernel

private theorem box19941_23_gram262_run : box19941_23_gram261_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram262_run0 :=
  box19941_23_gram262_run0_eq

private def box19941_23_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram262_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram262_left : Option (Grid 12) := box19941_23_gram262_leftRows.map Grid.ofRows
private theorem box19941_23_gram262_left_eq : splitChild? row19941Orientation.signs box19941_23_gram262_run0 0 0 1 11 (60200440474820) false = box19941_23_gram262_left := by decide +kernel

private def box19941_23_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram262_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram262_right : Option (Grid 12) := box19941_23_gram262_rightRows.map Grid.ofRows
private theorem box19941_23_gram262_right_eq : splitChild? row19941Orientation.signs box19941_23_gram262_run0 0 0 1 11 (60200440474820) true = box19941_23_gram262_right := by decide +kernel

private def box19941_23_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram262_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1))).map Grid.toRows)
private def box19941_23_gram263_run0 : Option (Grid 12) := box19941_23_gram263_run0Rows.map Grid.ofRows
private theorem box19941_23_gram263_run0_eq : (box19941_23_gram262_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1)) = box19941_23_gram263_run0 := by decide +kernel

private theorem box19941_23_gram263_run : box19941_23_gram262_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1) = box19941_23_gram263_run0 :=
  box19941_23_gram263_run0_eq

def box19941_23_gram263 : Tree 12 := .close 6 0xb43143ba43b554b1a3b153b1
private theorem box19941_23_gram263_checked : box19941_23_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram262_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram263_run (by decide +kernel)

private def box19941_23_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram262_right.bind (run row19941Orientation.signs 3 0xa5b154b1b051))).map Grid.toRows)
private def box19941_23_gram264_run0 : Option (Grid 12) := box19941_23_gram264_run0Rows.map Grid.ofRows
private theorem box19941_23_gram264_run0_eq : (box19941_23_gram262_right.bind (run row19941Orientation.signs 3 0xa5b154b1b051)) = box19941_23_gram264_run0 := by decide +kernel

private theorem box19941_23_gram264_run : box19941_23_gram262_right.bind (run row19941Orientation.signs 3 0xa5b154b1b051) = box19941_23_gram264_run0 :=
  box19941_23_gram264_run0_eq

private def box19941_23_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram264_run0 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram264_left : Option (Grid 12) := box19941_23_gram264_leftRows.map Grid.ofRows
private theorem box19941_23_gram264_left_eq : splitChild? row19941Orientation.signs box19941_23_gram264_run0 0 0 3 11 (-105745263104633) false = box19941_23_gram264_left := by decide +kernel

private def box19941_23_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram264_run0 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram264_right : Option (Grid 12) := box19941_23_gram264_rightRows.map Grid.ofRows
private theorem box19941_23_gram264_right_eq : splitChild? row19941Orientation.signs box19941_23_gram264_run0 0 0 3 11 (-105745263104633) true = box19941_23_gram264_right := by decide +kernel

private def box19941_23_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram264_left.bind (run row19941Orientation.signs 18 0xb7a1b731b730b130b31071bab754b031703174bab754b07374b1705175ba74ba71bab731))).map Grid.toRows)
private def box19941_23_gram265_run0 : Option (Grid 12) := box19941_23_gram265_run0Rows.map Grid.ofRows
private theorem box19941_23_gram265_run0_eq : (box19941_23_gram264_left.bind (run row19941Orientation.signs 18 0xb7a1b731b730b130b31071bab754b031703174bab754b07374b1705175ba74ba71bab731)) = box19941_23_gram265_run0 := by decide +kernel

private theorem box19941_23_gram265_run : box19941_23_gram264_left.bind (run row19941Orientation.signs 18 0xb7a1b731b730b130b31071bab754b031703174bab754b07374b1705175ba74ba71bab731) = box19941_23_gram265_run0 :=
  box19941_23_gram265_run0_eq

def box19941_23_gram265 : Tree 12 := .close 18 0xb7a1b731b730b130b31071bab754b031703174bab754b07374b1705175ba74ba71bab731
private theorem box19941_23_gram265_checked : box19941_23_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram265_run (by decide +kernel)

private def box19941_23_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram264_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_23_gram266_run0 : Option (Grid 12) := box19941_23_gram266_run0Rows.map Grid.ofRows
private theorem box19941_23_gram266_run0_eq : (box19941_23_gram264_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_23_gram266_run0 := by decide +kernel

private theorem box19941_23_gram266_run : box19941_23_gram264_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_23_gram266_run0 :=
  box19941_23_gram266_run0_eq

def box19941_23_gram266 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_23_gram266_checked : box19941_23_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram266_run (by decide +kernel)

def box19941_23_gram264 : Tree 12 := .split 3 0xa5b154b1b051 3 11 (-105745263104633) box19941_23_gram265 box19941_23_gram266
private theorem box19941_23_gram264_checked : box19941_23_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram262_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram264_run box19941_23_gram264_left_eq box19941_23_gram264_right_eq box19941_23_gram265_checked box19941_23_gram266_checked

def box19941_23_gram262 : Tree 12 := .split 1 0xa1b4 1 11 (60200440474820) box19941_23_gram263 box19941_23_gram264
private theorem box19941_23_gram262_checked : box19941_23_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram262_run box19941_23_gram262_left_eq box19941_23_gram262_right_eq box19941_23_gram263_checked box19941_23_gram264_checked

private def box19941_23_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram261_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram267_run0 : Option (Grid 12) := box19941_23_gram267_run0Rows.map Grid.ofRows
private theorem box19941_23_gram267_run0_eq : (box19941_23_gram261_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram267_run0 := by decide +kernel

private theorem box19941_23_gram267_run : box19941_23_gram261_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram267_run0 :=
  box19941_23_gram267_run0_eq

private def box19941_23_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram267_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram267_left : Option (Grid 12) := box19941_23_gram267_leftRows.map Grid.ofRows
private theorem box19941_23_gram267_left_eq : splitChild? row19941Orientation.signs box19941_23_gram267_run0 0 0 1 11 (60200440474820) false = box19941_23_gram267_left := by decide +kernel

private def box19941_23_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram267_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram267_right : Option (Grid 12) := box19941_23_gram267_rightRows.map Grid.ofRows
private theorem box19941_23_gram267_right_eq : splitChild? row19941Orientation.signs box19941_23_gram267_run0 0 0 1 11 (60200440474820) true = box19941_23_gram267_right := by decide +kernel

private def box19941_23_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram267_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051))).map Grid.toRows)
private def box19941_23_gram268_run0 : Option (Grid 12) := box19941_23_gram268_run0Rows.map Grid.ofRows
private theorem box19941_23_gram268_run0_eq : (box19941_23_gram267_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051)) = box19941_23_gram268_run0 := by decide +kernel

private theorem box19941_23_gram268_run : box19941_23_gram267_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051) = box19941_23_gram268_run0 :=
  box19941_23_gram268_run0_eq

def box19941_23_gram268 : Tree 12 := .close 5 0xb051b031503153b1b051
private theorem box19941_23_gram268_checked : box19941_23_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram267_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram268_run (by decide +kernel)

private def box19941_23_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram267_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a4b75474baa1b475a4a5b174b154b1b731))).map Grid.toRows)
private def box19941_23_gram269_run0 : Option (Grid 12) := box19941_23_gram269_run0Rows.map Grid.ofRows
private theorem box19941_23_gram269_run0_eq : (box19941_23_gram267_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a4b75474baa1b475a4a5b174b154b1b731)) = box19941_23_gram269_run0 := by decide +kernel

private theorem box19941_23_gram269_run : box19941_23_gram267_right.bind (run row19941Orientation.signs 13 0xb7a1b74174ba71bab7a4b75474baa1b475a4a5b174b154b1b731) = box19941_23_gram269_run0 :=
  box19941_23_gram269_run0_eq

def box19941_23_gram269 : Tree 12 := .close 13 0xb7a1b74174ba71bab7a4b75474baa1b475a4a5b174b154b1b731
private theorem box19941_23_gram269_checked : box19941_23_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram267_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram269_run (by decide +kernel)

def box19941_23_gram267 : Tree 12 := .split 1 0xa1b4 1 11 (60200440474820) box19941_23_gram268 box19941_23_gram269
private theorem box19941_23_gram267_checked : box19941_23_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram261_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram267_run box19941_23_gram267_left_eq box19941_23_gram267_right_eq box19941_23_gram268_checked box19941_23_gram269_checked

def box19941_23_gram261 : Tree 12 := .split 0 0x0 4 11 (94359057447178) box19941_23_gram262 box19941_23_gram267
private theorem box19941_23_gram261_checked : box19941_23_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram261_run box19941_23_gram261_left_eq box19941_23_gram261_right_eq box19941_23_gram262_checked box19941_23_gram267_checked

private def box19941_23_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram260_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_23_gram270_run0 : Option (Grid 12) := box19941_23_gram270_run0Rows.map Grid.ofRows
private theorem box19941_23_gram270_run0_eq : (box19941_23_gram260_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_23_gram270_run0 := by decide +kernel

private theorem box19941_23_gram270_run : box19941_23_gram260_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_23_gram270_run0 :=
  box19941_23_gram270_run0_eq

def box19941_23_gram270 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_23_gram270_checked : box19941_23_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram270_run (by decide +kernel)

def box19941_23_gram260 : Tree 12 := .split 1 0xb051 3 11 (-94359057447180) box19941_23_gram261 box19941_23_gram270
private theorem box19941_23_gram260_checked : box19941_23_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram244_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram260_run box19941_23_gram260_left_eq box19941_23_gram260_right_eq box19941_23_gram261_checked box19941_23_gram270_checked

def box19941_23_gram244 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram245 box19941_23_gram260
private theorem box19941_23_gram244_checked : box19941_23_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram244_run box19941_23_gram244_left_eq box19941_23_gram244_right_eq box19941_23_gram245_checked box19941_23_gram260_checked

def box19941_23_gram218 : Tree 12 := .split 0 0x0 4 11 (71586646132273) box19941_23_gram219 box19941_23_gram244
theorem box19941_23_gram218_checked : box19941_23_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram218_run box19941_23_gram218_left_eq box19941_23_gram218_right_eq box19941_23_gram219_checked box19941_23_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
