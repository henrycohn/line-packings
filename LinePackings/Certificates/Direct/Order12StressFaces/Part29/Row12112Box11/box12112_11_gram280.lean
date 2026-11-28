module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram228_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_11_gram280_run0 : Option (Grid 12) := box12112_11_gram280_run0Rows.map Grid.ofRows
private theorem box12112_11_gram280_run0_eq : (box12112_11_gram228_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_11_gram280_run0 := by decide +kernel

private theorem box12112_11_gram280_run : box12112_11_gram228_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_11_gram280_run0 :=
  box12112_11_gram280_run0_eq

private def box12112_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram280_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram280_left : Option (Grid 12) := box12112_11_gram280_leftRows.map Grid.ofRows
private theorem box12112_11_gram280_left_eq : splitChild? row12112Orientation.signs box12112_11_gram280_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram280_left := by decide +kernel

private def box12112_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram280_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram280_right : Option (Grid 12) := box12112_11_gram280_rightRows.map Grid.ofRows
private theorem box12112_11_gram280_right_eq : splitChild? row12112Orientation.signs box12112_11_gram280_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram280_right := by decide +kernel

private theorem box12112_11_gram281_run : box12112_11_gram280_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram280_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram280_left

private def box12112_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram280_left 0 0 2 3 (52301262097530) false).map Grid.toRows)
private def box12112_11_gram281_left : Option (Grid 12) := box12112_11_gram281_leftRows.map Grid.ofRows
private theorem box12112_11_gram281_left_eq : splitChild? row12112Orientation.signs box12112_11_gram280_left 0 0 2 3 (52301262097530) false = box12112_11_gram281_left := by decide +kernel

private def box12112_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram280_left 0 0 2 3 (52301262097530) true).map Grid.toRows)
private def box12112_11_gram281_right : Option (Grid 12) := box12112_11_gram281_rightRows.map Grid.ofRows
private theorem box12112_11_gram281_right_eq : splitChild? row12112Orientation.signs box12112_11_gram280_left 0 0 2 3 (52301262097530) true = box12112_11_gram281_right := by decide +kernel

private def box12112_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram281_left.bind (run row12112Orientation.signs 7 0x7263768360828652653260322130))).map Grid.toRows)
private def box12112_11_gram282_run0 : Option (Grid 12) := box12112_11_gram282_run0Rows.map Grid.ofRows
private theorem box12112_11_gram282_run0_eq : (box12112_11_gram281_left.bind (run row12112Orientation.signs 7 0x7263768360828652653260322130)) = box12112_11_gram282_run0 := by decide +kernel

private theorem box12112_11_gram282_run : box12112_11_gram281_left.bind (run row12112Orientation.signs 7 0x7263768360828652653260322130) = box12112_11_gram282_run0 :=
  box12112_11_gram282_run0_eq

private def box12112_11_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram282_run0 0 0 3 6 (-10136038120407) false).map Grid.toRows)
private def box12112_11_gram282_left : Option (Grid 12) := box12112_11_gram282_leftRows.map Grid.ofRows
private theorem box12112_11_gram282_left_eq : splitChild? row12112Orientation.signs box12112_11_gram282_run0 0 0 3 6 (-10136038120407) false = box12112_11_gram282_left := by decide +kernel

private def box12112_11_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram282_run0 0 0 3 6 (-10136038120407) true).map Grid.toRows)
private def box12112_11_gram282_right : Option (Grid 12) := box12112_11_gram282_rightRows.map Grid.ofRows
private theorem box12112_11_gram282_right_eq : splitChild? row12112Orientation.signs box12112_11_gram282_run0 0 0 3 6 (-10136038120407) true = box12112_11_gram282_right := by decide +kernel

private def box12112_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram282_left.bind (run row12112Orientation.signs 14 0x65325386815365325132538651635162653253867683b26386326132))).map Grid.toRows)
private def box12112_11_gram283_run0 : Option (Grid 12) := box12112_11_gram283_run0Rows.map Grid.ofRows
private theorem box12112_11_gram283_run0_eq : (box12112_11_gram282_left.bind (run row12112Orientation.signs 14 0x65325386815365325132538651635162653253867683b26386326132)) = box12112_11_gram283_run0 := by decide +kernel

private theorem box12112_11_gram283_run : box12112_11_gram282_left.bind (run row12112Orientation.signs 14 0x65325386815365325132538651635162653253867683b26386326132) = box12112_11_gram283_run0 :=
  box12112_11_gram283_run0_eq

private def box12112_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram283_run0 0 0 2 8 (-90693294749381) false).map Grid.toRows)
private def box12112_11_gram283_left : Option (Grid 12) := box12112_11_gram283_leftRows.map Grid.ofRows
private theorem box12112_11_gram283_left_eq : splitChild? row12112Orientation.signs box12112_11_gram283_run0 0 0 2 8 (-90693294749381) false = box12112_11_gram283_left := by decide +kernel

private def box12112_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram283_run0 0 0 2 8 (-90693294749381) true).map Grid.toRows)
private def box12112_11_gram283_right : Option (Grid 12) := box12112_11_gram283_rightRows.map Grid.ofRows
private theorem box12112_11_gram283_right_eq : splitChild? row12112Orientation.signs box12112_11_gram283_run0 0 0 2 8 (-90693294749381) true = box12112_11_gram283_right := by decide +kernel

private def box12112_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram283_left.bind (run row12112Orientation.signs 32 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563b263b832653281322130a7b832b8a3b7b3875386a8b586b3b873b563b263b832a7b8b387a8b5b873b863b563b263b387b873b863b387b873b863b372b2767283))).map Grid.toRows)
private def box12112_11_gram284_run0 : Option (Grid 12) := box12112_11_gram284_run0Rows.map Grid.ofRows
private theorem box12112_11_gram284_run0_eq : (box12112_11_gram283_left.bind (run row12112Orientation.signs 32 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563b263b832653281322130a7b832b8a3b7b3875386a8b586b3b873b563b263b832a7b8b387a8b5b873b863b563b263b387b873b863b387b873b863b372b2767283)) = box12112_11_gram284_run0 := by decide +kernel

private def box12112_11_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram284_run0.bind (run row12112Orientation.signs 21 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563))).map Grid.toRows)
private def box12112_11_gram284_run32 : Option (Grid 12) := box12112_11_gram284_run32Rows.map Grid.ofRows
private theorem box12112_11_gram284_run32_eq : (box12112_11_gram284_run0.bind (run row12112Orientation.signs 21 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563)) = box12112_11_gram284_run32 := by decide +kernel

private theorem box12112_11_gram284_run : box12112_11_gram283_left.bind (run row12112Orientation.signs 53 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563b263b832653281322130a7b832b8a3b7b3875386a8b586b3b873b563b263b832a7b8b387a8b5b873b863b563b263b387b873b863b387b873b863b372b2767283) = box12112_11_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563b263b832653281322130a7b832b8a3b7b3875386a8b586b3b873b563b263b832a7b8b387a8b5b873b863b563b263b387b873b863b387b873b863b372b2767283 box12112_11_gram284_run0_eq (box12112_11_gram284_run32_eq)

def box12112_11_gram284 : Tree 12 := .close 53 0xa194a9829182a1525132a2312130a3b8a2b832b8b387a18753869286a8b5a3b586b382b3b283b873b563b263b832653281322130a7b832b8a3b7b3875386a8b586b3b873b563b263b832a7b8b387a8b5b873b863b563b263b387b873b863b387b873b863b372b2767283
private theorem box12112_11_gram284_checked : box12112_11_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram284_run (by decide +kernel)

private def box12112_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram283_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_11_gram285_run0 : Option (Grid 12) := box12112_11_gram285_run0Rows.map Grid.ofRows
private theorem box12112_11_gram285_run0_eq : (box12112_11_gram283_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_11_gram285_run0 := by decide +kernel

private theorem box12112_11_gram285_run : box12112_11_gram283_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_11_gram285_run0 :=
  box12112_11_gram285_run0_eq

def box12112_11_gram285 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_11_gram285_checked : box12112_11_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram285_run (by decide +kernel)

def box12112_11_gram283 : Tree 12 := .split 14 0x65325386815365325132538651635162653253867683b26386326132 2 8 (-90693294749381) box12112_11_gram284 box12112_11_gram285
private theorem box12112_11_gram283_checked : box12112_11_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram283_run box12112_11_gram283_left_eq box12112_11_gram283_right_eq box12112_11_gram284_checked box12112_11_gram285_checked

private def box12112_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram282_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1526532b13251322130a2b832b7b3875386a8b57283b873b863b563b263b387b873b173b863b3723286b2767683728382635163863251628652653261326130))).map Grid.toRows)
private def box12112_11_gram286_run0 : Option (Grid 12) := box12112_11_gram286_run0Rows.map Grid.ofRows
private theorem box12112_11_gram286_run0_eq : (box12112_11_gram282_right.bind (run row12112Orientation.signs 32 0xb1a5b563a1526532b13251322130a2b832b7b3875386a8b57283b873b863b563b263b387b873b173b863b3723286b2767683728382635163863251628652653261326130)) = box12112_11_gram286_run0 := by decide +kernel

private def box12112_11_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram286_run0.bind (run row12112Orientation.signs 2 0xb1a5b563))).map Grid.toRows)
private def box12112_11_gram286_run32 : Option (Grid 12) := box12112_11_gram286_run32Rows.map Grid.ofRows
private theorem box12112_11_gram286_run32_eq : (box12112_11_gram286_run0.bind (run row12112Orientation.signs 2 0xb1a5b563)) = box12112_11_gram286_run32 := by decide +kernel

private theorem box12112_11_gram286_run : box12112_11_gram282_right.bind (run row12112Orientation.signs 34 0xb1a5b563a1526532b13251322130a2b832b7b3875386a8b57283b873b863b563b263b387b873b173b863b3723286b2767683728382635163863251628652653261326130) = box12112_11_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5b563a1526532b13251322130a2b832b7b3875386a8b57283b873b863b563b263b387b873b173b863b3723286b2767683728382635163863251628652653261326130 box12112_11_gram286_run0_eq (box12112_11_gram286_run32_eq)

def box12112_11_gram286 : Tree 12 := .close 34 0xb1a5b563a1526532b13251322130a2b832b7b3875386a8b57283b873b863b563b263b387b873b173b863b3723286b2767683728382635163863251628652653261326130
private theorem box12112_11_gram286_checked : box12112_11_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram286_run (by decide +kernel)

def box12112_11_gram282 : Tree 12 := .split 7 0x7263768360828652653260322130 3 6 (-10136038120407) box12112_11_gram283 box12112_11_gram286
private theorem box12112_11_gram282_checked : box12112_11_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram282_run box12112_11_gram282_left_eq box12112_11_gram282_right_eq box12112_11_gram283_checked box12112_11_gram286_checked

private def box12112_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram281_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_11_gram287_run0 : Option (Grid 12) := box12112_11_gram287_run0Rows.map Grid.ofRows
private theorem box12112_11_gram287_run0_eq : (box12112_11_gram281_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_11_gram287_run0 := by decide +kernel

private theorem box12112_11_gram287_run : box12112_11_gram281_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_11_gram287_run0 :=
  box12112_11_gram287_run0_eq

private def box12112_11_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram287_run0 0 0 3 6 (-10136038120407) false).map Grid.toRows)
private def box12112_11_gram287_left : Option (Grid 12) := box12112_11_gram287_leftRows.map Grid.ofRows
private theorem box12112_11_gram287_left_eq : splitChild? row12112Orientation.signs box12112_11_gram287_run0 0 0 3 6 (-10136038120407) false = box12112_11_gram287_left := by decide +kernel

private def box12112_11_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram287_run0 0 0 3 6 (-10136038120407) true).map Grid.toRows)
private def box12112_11_gram287_right : Option (Grid 12) := box12112_11_gram287_rightRows.map Grid.ofRows
private theorem box12112_11_gram287_right_eq : splitChild? row12112Orientation.signs box12112_11_gram287_run0 0 0 3 6 (-10136038120407) true = box12112_11_gram287_right := by decide +kernel

private def box12112_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram287_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_11_gram288_run0 : Option (Grid 12) := box12112_11_gram288_run0Rows.map Grid.ofRows
private theorem box12112_11_gram288_run0_eq : (box12112_11_gram287_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_11_gram288_run0 := by decide +kernel

private theorem box12112_11_gram288_run : box12112_11_gram287_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_11_gram288_run0 :=
  box12112_11_gram288_run0_eq

private def box12112_11_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram288_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram288_left : Option (Grid 12) := box12112_11_gram288_leftRows.map Grid.ofRows
private theorem box12112_11_gram288_left_eq : splitChild? row12112Orientation.signs box12112_11_gram288_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram288_left := by decide +kernel

private def box12112_11_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram288_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram288_right : Option (Grid 12) := box12112_11_gram288_rightRows.map Grid.ofRows
private theorem box12112_11_gram288_right_eq : splitChild? row12112Orientation.signs box12112_11_gram288_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram288_right := by decide +kernel

private theorem box12112_11_gram289_run : box12112_11_gram288_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram288_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram288_left

private def box12112_11_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram288_left 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram289_left : Option (Grid 12) := box12112_11_gram289_leftRows.map Grid.ofRows
private theorem box12112_11_gram289_left_eq : splitChild? row12112Orientation.signs box12112_11_gram288_left 0 0 2 3 (68690098786537) false = box12112_11_gram289_left := by decide +kernel

private def box12112_11_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram288_left 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram289_right : Option (Grid 12) := box12112_11_gram289_rightRows.map Grid.ofRows
private theorem box12112_11_gram289_right_eq : splitChild? row12112Orientation.signs box12112_11_gram288_left 0 0 2 3 (68690098786537) true = box12112_11_gram289_right := by decide +kernel

private def box12112_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram289_left.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130))).map Grid.toRows)
private def box12112_11_gram290_run0 : Option (Grid 12) := box12112_11_gram290_run0Rows.map Grid.ofRows
private theorem box12112_11_gram290_run0_eq : (box12112_11_gram289_left.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130)) = box12112_11_gram290_run0 := by decide +kernel

private theorem box12112_11_gram290_run : box12112_11_gram289_left.bind (run row12112Orientation.signs 21 0xb372b263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130) = box12112_11_gram290_run0 :=
  box12112_11_gram290_run0_eq

private def box12112_11_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram290_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram290_left : Option (Grid 12) := box12112_11_gram290_leftRows.map Grid.ofRows
private theorem box12112_11_gram290_left_eq : splitChild? row12112Orientation.signs box12112_11_gram290_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram290_left := by decide +kernel

private def box12112_11_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram290_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram290_right : Option (Grid 12) := box12112_11_gram290_rightRows.map Grid.ofRows
private theorem box12112_11_gram290_right_eq : splitChild? row12112Orientation.signs box12112_11_gram290_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram290_right := by decide +kernel

private def box12112_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram290_left.bind (run row12112Orientation.signs 29 0xb2637263b37276b37263b37276b3b2637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532))).map Grid.toRows)
private def box12112_11_gram291_run0 : Option (Grid 12) := box12112_11_gram291_run0Rows.map Grid.ofRows
private theorem box12112_11_gram291_run0_eq : (box12112_11_gram290_left.bind (run row12112Orientation.signs 29 0xb2637263b37276b37263b37276b3b2637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532)) = box12112_11_gram291_run0 := by decide +kernel

private theorem box12112_11_gram291_run : box12112_11_gram290_left.bind (run row12112Orientation.signs 29 0xb2637263b37276b37263b37276b3b2637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532) = box12112_11_gram291_run0 :=
  box12112_11_gram291_run0_eq

private def box12112_11_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram291_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram291_left : Option (Grid 12) := box12112_11_gram291_leftRows.map Grid.ofRows
private theorem box12112_11_gram291_left_eq : splitChild? row12112Orientation.signs box12112_11_gram291_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram291_left := by decide +kernel

private def box12112_11_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram291_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram291_right : Option (Grid 12) := box12112_11_gram291_rightRows.map Grid.ofRows
private theorem box12112_11_gram291_right_eq : splitChild? row12112Orientation.signs box12112_11_gram291_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram291_right := by decide +kernel

private def box12112_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram291_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b2636582538291825182b372863281327132))).map Grid.toRows)
private def box12112_11_gram292_run0 : Option (Grid 12) := box12112_11_gram292_run0Rows.map Grid.ofRows
private theorem box12112_11_gram292_run0_eq : (box12112_11_gram291_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b2636582538291825182b372863281327132)) = box12112_11_gram292_run0 := by decide +kernel

private theorem box12112_11_gram292_run : box12112_11_gram291_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563b2636582538291825182b372863281327132) = box12112_11_gram292_run0 :=
  box12112_11_gram292_run0_eq

def box12112_11_gram292 : Tree 12 := .close 14 0x21b7b1a5a1947283b563b2636582538291825182b372863281327132
private theorem box12112_11_gram292_checked : box12112_11_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram292_run (by decide +kernel)

private def box12112_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram291_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132))).map Grid.toRows)
private def box12112_11_gram293_run0 : Option (Grid 12) := box12112_11_gram293_run0Rows.map Grid.ofRows
private theorem box12112_11_gram293_run0_eq : (box12112_11_gram291_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132)) = box12112_11_gram293_run0 := by decide +kernel

private theorem box12112_11_gram293_run : box12112_11_gram291_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132) = box12112_11_gram293_run0 :=
  box12112_11_gram293_run0_eq

def box12112_11_gram293 : Tree 12 := .close 12 0x21b7b1a5a1947283b5636582538291825182863281327132
private theorem box12112_11_gram293_checked : box12112_11_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram293_run (by decide +kernel)

def box12112_11_gram291 : Tree 12 := .split 29 0xb2637263b37276b37263b37276b3b2637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532 2 8 (-101108986783526) box12112_11_gram292 box12112_11_gram293
private theorem box12112_11_gram291_checked : box12112_11_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram291_run box12112_11_gram291_left_eq box12112_11_gram291_right_eq box12112_11_gram292_checked box12112_11_gram293_checked

private def box12112_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram290_right.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b2639182653271325132b38753869286b8738673b86372636532b387538676b3b8738673b863b38776b3b873b86386326532))).map Grid.toRows)
private def box12112_11_gram294_run0 : Option (Grid 12) := box12112_11_gram294_run0Rows.map Grid.ofRows
private theorem box12112_11_gram294_run0_eq : (box12112_11_gram290_right.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b2639182653271325132b38753869286b8738673b86372636532b387538676b3b8738673b863b38776b3b873b86386326532)) = box12112_11_gram294_run0 := by decide +kernel

private theorem box12112_11_gram294_run : box12112_11_gram290_right.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b2639182653271325132b38753869286b8738673b86372636532b387538676b3b8738673b863b38776b3b873b86386326532) = box12112_11_gram294_run0 :=
  box12112_11_gram294_run0_eq

def box12112_11_gram294 : Tree 12 := .close 29 0x21b7b1a5a194b563b2639182653271325132b38753869286b8738673b86372636532b387538676b3b8738673b863b38776b3b873b86386326532
private theorem box12112_11_gram294_checked : box12112_11_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram294_run (by decide +kernel)

def box12112_11_gram290 : Tree 12 := .split 21 0xb372b263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130 3 6 (-22143845714880) box12112_11_gram291 box12112_11_gram294
private theorem box12112_11_gram290_checked : box12112_11_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram290_run box12112_11_gram290_left_eq box12112_11_gram290_right_eq box12112_11_gram291_checked box12112_11_gram294_checked

private def box12112_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram289_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_11_gram295_run0 : Option (Grid 12) := box12112_11_gram295_run0Rows.map Grid.ofRows
private theorem box12112_11_gram295_run0_eq : (box12112_11_gram289_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_11_gram295_run0 := by decide +kernel

private theorem box12112_11_gram295_run : box12112_11_gram289_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_11_gram295_run0 :=
  box12112_11_gram295_run0_eq

private def box12112_11_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram295_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram295_left : Option (Grid 12) := box12112_11_gram295_leftRows.map Grid.ofRows
private theorem box12112_11_gram295_left_eq : splitChild? row12112Orientation.signs box12112_11_gram295_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram295_left := by decide +kernel

private def box12112_11_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram295_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram295_right : Option (Grid 12) := box12112_11_gram295_rightRows.map Grid.ofRows
private theorem box12112_11_gram295_right_eq : splitChild? row12112Orientation.signs box12112_11_gram295_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram295_right := by decide +kernel

private def box12112_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram295_left.bind (run row12112Orientation.signs 18 0x806386909071918281329021867381737632713270327283726390639362863261326032))).map Grid.toRows)
private def box12112_11_gram296_run0 : Option (Grid 12) := box12112_11_gram296_run0Rows.map Grid.ofRows
private theorem box12112_11_gram296_run0_eq : (box12112_11_gram295_left.bind (run row12112Orientation.signs 18 0x806386909071918281329021867381737632713270327283726390639362863261326032)) = box12112_11_gram296_run0 := by decide +kernel

private theorem box12112_11_gram296_run : box12112_11_gram295_left.bind (run row12112Orientation.signs 18 0x806386909071918281329021867381737632713270327283726390639362863261326032) = box12112_11_gram296_run0 :=
  box12112_11_gram296_run0_eq

private def box12112_11_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram296_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram296_left : Option (Grid 12) := box12112_11_gram296_leftRows.map Grid.ofRows
private theorem box12112_11_gram296_left_eq : splitChild? row12112Orientation.signs box12112_11_gram296_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram296_left := by decide +kernel

private def box12112_11_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram296_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram296_right : Option (Grid 12) := box12112_11_gram296_rightRows.map Grid.ofRows
private theorem box12112_11_gram296_right_eq : splitChild? row12112Orientation.signs box12112_11_gram296_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram296_right := by decide +kernel

private def box12112_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram296_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690))).map Grid.toRows)
private def box12112_11_gram297_run0 : Option (Grid 12) := box12112_11_gram297_run0Rows.map Grid.ofRows
private theorem box12112_11_gram297_run0_eq : (box12112_11_gram296_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690)) = box12112_11_gram297_run0 := by decide +kernel

private theorem box12112_11_gram297_run : box12112_11_gram296_left.bind (run row12112Orientation.signs 12 0x819691868163869292716198928672837183863281328690) = box12112_11_gram297_run0 :=
  box12112_11_gram297_run0_eq

def box12112_11_gram297 : Tree 12 := .close 12 0x819691868163869292716198928672837183863281328690
private theorem box12112_11_gram297_checked : box12112_11_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram297_run (by decide +kernel)

private def box12112_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram296_right.bind (run row12112Orientation.signs 16 0x6194648384914391869091829082905292719286728371838063508286328132))).map Grid.toRows)
private def box12112_11_gram298_run0 : Option (Grid 12) := box12112_11_gram298_run0Rows.map Grid.ofRows
private theorem box12112_11_gram298_run0_eq : (box12112_11_gram296_right.bind (run row12112Orientation.signs 16 0x6194648384914391869091829082905292719286728371838063508286328132)) = box12112_11_gram298_run0 := by decide +kernel

private theorem box12112_11_gram298_run : box12112_11_gram296_right.bind (run row12112Orientation.signs 16 0x6194648384914391869091829082905292719286728371838063508286328132) = box12112_11_gram298_run0 :=
  box12112_11_gram298_run0_eq

def box12112_11_gram298 : Tree 12 := .close 16 0x6194648384914391869091829082905292719286728371838063508286328132
private theorem box12112_11_gram298_checked : box12112_11_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram298_run (by decide +kernel)

def box12112_11_gram296 : Tree 12 := .split 18 0x806386909071918281329021867381737632713270327283726390639362863261326032 2 8 (-101108986783526) box12112_11_gram297 box12112_11_gram298
private theorem box12112_11_gram296_checked : box12112_11_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram296_run box12112_11_gram296_left_eq box12112_11_gram296_right_eq box12112_11_gram297_checked box12112_11_gram298_checked

private def box12112_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram295_right.bind (run row12112Orientation.signs 4 0x8652653261326032))).map Grid.toRows)
private def box12112_11_gram299_run0 : Option (Grid 12) := box12112_11_gram299_run0Rows.map Grid.ofRows
private theorem box12112_11_gram299_run0_eq : (box12112_11_gram295_right.bind (run row12112Orientation.signs 4 0x8652653261326032)) = box12112_11_gram299_run0 := by decide +kernel

private theorem box12112_11_gram299_run : box12112_11_gram295_right.bind (run row12112Orientation.signs 4 0x8652653261326032) = box12112_11_gram299_run0 :=
  box12112_11_gram299_run0_eq

private def box12112_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram299_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram299_left : Option (Grid 12) := box12112_11_gram299_leftRows.map Grid.ofRows
private theorem box12112_11_gram299_left_eq : splitChild? row12112Orientation.signs box12112_11_gram299_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram299_left := by decide +kernel

private def box12112_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram299_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram299_right : Option (Grid 12) := box12112_11_gram299_rightRows.map Grid.ofRows
private theorem box12112_11_gram299_right_eq : splitChild? row12112Orientation.signs box12112_11_gram299_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram299_right := by decide +kernel

private def box12112_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram299_left.bind (run row12112Orientation.signs 32 0x8641869084909086849190718690619891838063869290829362905280327032927192867283718372638063918295628632813292717683865281526532513250327283958253825082))).map Grid.toRows)
private def box12112_11_gram300_run0 : Option (Grid 12) := box12112_11_gram300_run0Rows.map Grid.ofRows
private theorem box12112_11_gram300_run0_eq : (box12112_11_gram299_left.bind (run row12112Orientation.signs 32 0x8641869084909086849190718690619891838063869290829362905280327032927192867283718372638063918295628632813292717683865281526532513250327283958253825082)) = box12112_11_gram300_run0 := by decide +kernel

private def box12112_11_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram300_run0.bind (run row12112Orientation.signs 5 0x86418690849090868491))).map Grid.toRows)
private def box12112_11_gram300_run32 : Option (Grid 12) := box12112_11_gram300_run32Rows.map Grid.ofRows
private theorem box12112_11_gram300_run32_eq : (box12112_11_gram300_run0.bind (run row12112Orientation.signs 5 0x86418690849090868491)) = box12112_11_gram300_run32 := by decide +kernel

private theorem box12112_11_gram300_run : box12112_11_gram299_left.bind (run row12112Orientation.signs 37 0x8641869084909086849190718690619891838063869290829362905280327032927192867283718372638063918295628632813292717683865281526532513250327283958253825082) = box12112_11_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8641869084909086849190718690619891838063869290829362905280327032927192867283718372638063918295628632813292717683865281526532513250327283958253825082 box12112_11_gram300_run0_eq (box12112_11_gram300_run32_eq)

def box12112_11_gram300 : Tree 12 := .close 37 0x8641869084909086849190718690619891838063869290829362905280327032927192867283718372638063918295628632813292717683865281526532513250327283958253825082
private theorem box12112_11_gram300_checked : box12112_11_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram300_run (by decide +kernel)

private def box12112_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram299_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276b165a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_11_gram301_run0 : Option (Grid 12) := box12112_11_gram301_run0Rows.map Grid.ofRows
private theorem box12112_11_gram301_run0_eq : (box12112_11_gram299_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276b165a19476837283718365829182518286328132)) = box12112_11_gram301_run0 := by decide +kernel

private theorem box12112_11_gram301_run : box12112_11_gram299_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276b165a19476837283718365829182518286328132) = box12112_11_gram301_run0 :=
  box12112_11_gram301_run0_eq

def box12112_11_gram301 : Tree 12 := .close 18 0x21b7b1a5b563b263b372b263b372b276b165a19476837283718365829182518286328132
private theorem box12112_11_gram301_checked : box12112_11_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram301_run (by decide +kernel)

def box12112_11_gram299 : Tree 12 := .split 4 0x8652653261326032 2 8 (-101108986783526) box12112_11_gram300 box12112_11_gram301
private theorem box12112_11_gram299_checked : box12112_11_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram299_run box12112_11_gram299_left_eq box12112_11_gram299_right_eq box12112_11_gram300_checked box12112_11_gram301_checked

def box12112_11_gram295 : Tree 12 := .split 4 0x9271728351322130 3 6 (-22143845714880) box12112_11_gram296 box12112_11_gram299
private theorem box12112_11_gram295_checked : box12112_11_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram295_run box12112_11_gram295_left_eq box12112_11_gram295_right_eq box12112_11_gram296_checked box12112_11_gram299_checked

def box12112_11_gram289 : Tree 12 := .split 0 0x0 2 3 (68690098786537) box12112_11_gram290 box12112_11_gram295
private theorem box12112_11_gram289_checked : box12112_11_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram289_run box12112_11_gram289_left_eq box12112_11_gram289_right_eq box12112_11_gram290_checked box12112_11_gram295_checked

private def box12112_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram288_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_11_gram302_run0 : Option (Grid 12) := box12112_11_gram302_run0Rows.map Grid.ofRows
private theorem box12112_11_gram302_run0_eq : (box12112_11_gram288_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_11_gram302_run0 := by decide +kernel

private theorem box12112_11_gram302_run : box12112_11_gram288_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_11_gram302_run0 :=
  box12112_11_gram302_run0_eq

private def box12112_11_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram302_run0 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram302_left : Option (Grid 12) := box12112_11_gram302_leftRows.map Grid.ofRows
private theorem box12112_11_gram302_left_eq : splitChild? row12112Orientation.signs box12112_11_gram302_run0 0 0 2 3 (68690098786537) false = box12112_11_gram302_left := by decide +kernel

private def box12112_11_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram302_run0 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram302_right : Option (Grid 12) := box12112_11_gram302_rightRows.map Grid.ofRows
private theorem box12112_11_gram302_right_eq : splitChild? row12112Orientation.signs box12112_11_gram302_run0 0 0 2 3 (68690098786537) true = box12112_11_gram302_right := by decide +kernel

private def box12112_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram302_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132))).map Grid.toRows)
private def box12112_11_gram303_run0 : Option (Grid 12) := box12112_11_gram303_run0Rows.map Grid.ofRows
private theorem box12112_11_gram303_run0_eq : (box12112_11_gram302_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132)) = box12112_11_gram303_run0 := by decide +kernel

private theorem box12112_11_gram303_run : box12112_11_gram302_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132) = box12112_11_gram303_run0 :=
  box12112_11_gram303_run0_eq

def box12112_11_gram303 : Tree 12 := .close 10 0x4321439842859362846142109286863281326132
private theorem box12112_11_gram303_checked : box12112_11_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram303_run (by decide +kernel)

private def box12112_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram302_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b37292714210b276b16576837283b2639182518286328132613251322130))).map Grid.toRows)
private def box12112_11_gram304_run0 : Option (Grid 12) := box12112_11_gram304_run0Rows.map Grid.ofRows
private theorem box12112_11_gram304_run0_eq : (box12112_11_gram302_right.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b37292714210b276b16576837283b2639182518286328132613251322130)) = box12112_11_gram304_run0 := by decide +kernel

private def box12112_11_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram304_run0.bind (run row12112Orientation.signs 18 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_11_gram304_run32 : Option (Grid 12) := box12112_11_gram304_run32Rows.map Grid.ofRows
private theorem box12112_11_gram304_run32_eq : (box12112_11_gram304_run0.bind (run row12112Orientation.signs 18 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873)) = box12112_11_gram304_run32 := by decide +kernel

private theorem box12112_11_gram304_run : box12112_11_gram302_right.bind (run row12112Orientation.signs 50 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b37292714210b276b16576837283b2639182518286328132613251322130) = box12112_11_gram304_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b37292714210b276b16576837283b2639182518286328132613251322130 box12112_11_gram304_run0_eq (box12112_11_gram304_run32_eq)

private def box12112_11_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram304_run32 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram304_left : Option (Grid 12) := box12112_11_gram304_leftRows.map Grid.ofRows
private theorem box12112_11_gram304_left_eq : splitChild? row12112Orientation.signs box12112_11_gram304_run32 0 0 3 6 (-22143845714880) false = box12112_11_gram304_left := by decide +kernel

private def box12112_11_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram304_run32 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram304_right : Option (Grid 12) := box12112_11_gram304_rightRows.map Grid.ofRows
private theorem box12112_11_gram304_right_eq : splitChild? row12112Orientation.signs box12112_11_gram304_run32 0 0 3 6 (-22143845714880) true = box12112_11_gram304_right := by decide +kernel

private def box12112_11_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram304_left.bind (run row12112Orientation.signs 10 0x619491848421429692868673648076b380636032))).map Grid.toRows)
private def box12112_11_gram305_run0 : Option (Grid 12) := box12112_11_gram305_run0Rows.map Grid.ofRows
private theorem box12112_11_gram305_run0_eq : (box12112_11_gram304_left.bind (run row12112Orientation.signs 10 0x619491848421429692868673648076b380636032)) = box12112_11_gram305_run0 := by decide +kernel

private theorem box12112_11_gram305_run : box12112_11_gram304_left.bind (run row12112Orientation.signs 10 0x619491848421429692868673648076b380636032) = box12112_11_gram305_run0 :=
  box12112_11_gram305_run0_eq

def box12112_11_gram305 : Tree 12 := .close 10 0x619491848421429692868673648076b380636032
private theorem box12112_11_gram305_checked : box12112_11_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram305_run (by decide +kernel)

private def box12112_11_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram304_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563918265327132b387538692868673b863726386326532))).map Grid.toRows)
private def box12112_11_gram306_run0 : Option (Grid 12) := box12112_11_gram306_run0Rows.map Grid.ofRows
private theorem box12112_11_gram306_run0_eq : (box12112_11_gram304_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563918265327132b387538692868673b863726386326532)) = box12112_11_gram306_run0 := by decide +kernel

private theorem box12112_11_gram306_run : box12112_11_gram304_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563918265327132b387538692868673b863726386326532) = box12112_11_gram306_run0 :=
  box12112_11_gram306_run0_eq

def box12112_11_gram306 : Tree 12 := .close 15 0x21b7b1a5a194b563918265327132b387538692868673b863726386326532
private theorem box12112_11_gram306_checked : box12112_11_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram306_run (by decide +kernel)

def box12112_11_gram304 : Tree 12 := .split 50 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b37292714210b276b16576837283b2639182518286328132613251322130 3 6 (-22143845714880) box12112_11_gram305 box12112_11_gram306
private theorem box12112_11_gram304_checked : box12112_11_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram304_run box12112_11_gram304_left_eq box12112_11_gram304_right_eq box12112_11_gram305_checked box12112_11_gram306_checked

def box12112_11_gram302 : Tree 12 := .split 1 0x8652 2 3 (68690098786537) box12112_11_gram303 box12112_11_gram304
private theorem box12112_11_gram302_checked : box12112_11_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram302_run box12112_11_gram302_left_eq box12112_11_gram302_right_eq box12112_11_gram303_checked box12112_11_gram304_checked

def box12112_11_gram288 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-89453929917239) box12112_11_gram289 box12112_11_gram302
private theorem box12112_11_gram288_checked : box12112_11_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram288_run box12112_11_gram288_left_eq box12112_11_gram288_right_eq box12112_11_gram289_checked box12112_11_gram302_checked

private def box12112_11_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram287_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_11_gram307_run0 : Option (Grid 12) := box12112_11_gram307_run0Rows.map Grid.ofRows
private theorem box12112_11_gram307_run0_eq : (box12112_11_gram287_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_11_gram307_run0 := by decide +kernel

private theorem box12112_11_gram307_run : box12112_11_gram287_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_11_gram307_run0 :=
  box12112_11_gram307_run0_eq

private def box12112_11_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram307_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram307_left : Option (Grid 12) := box12112_11_gram307_leftRows.map Grid.ofRows
private theorem box12112_11_gram307_left_eq : splitChild? row12112Orientation.signs box12112_11_gram307_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram307_left := by decide +kernel

private def box12112_11_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram307_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram307_right : Option (Grid 12) := box12112_11_gram307_rightRows.map Grid.ofRows
private theorem box12112_11_gram307_right_eq : splitChild? row12112Orientation.signs box12112_11_gram307_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram307_right := by decide +kernel

private theorem box12112_11_gram308_run : box12112_11_gram307_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram307_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram307_left

private def box12112_11_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram307_left 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram308_left : Option (Grid 12) := box12112_11_gram308_leftRows.map Grid.ofRows
private theorem box12112_11_gram308_left_eq : splitChild? row12112Orientation.signs box12112_11_gram307_left 0 0 2 3 (68690098786537) false = box12112_11_gram308_left := by decide +kernel

private def box12112_11_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram307_left 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram308_right : Option (Grid 12) := box12112_11_gram308_rightRows.map Grid.ofRows
private theorem box12112_11_gram308_right_eq : splitChild? row12112Orientation.signs box12112_11_gram307_left 0 0 2 3 (68690098786537) true = box12112_11_gram308_right := by decide +kernel

private def box12112_11_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram308_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563a1526532b1325132a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532b3875386b873b863b263b372b263b372b162863281327283b2637263865281526532613251322130))).map Grid.toRows)
private def box12112_11_gram309_run0 : Option (Grid 12) := box12112_11_gram309_run0Rows.map Grid.ofRows
private theorem box12112_11_gram309_run0_eq : (box12112_11_gram308_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563a1526532b1325132a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532b3875386b873b863b263b372b263b372b162863281327283b2637263865281526532613251322130)) = box12112_11_gram309_run0 := by decide +kernel

private def box12112_11_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram309_run0.bind (run row12112Orientation.signs 11 0x81528132825151bab1a5b563a1526532b1325132a2b8))).map Grid.toRows)
private def box12112_11_gram309_run32 : Option (Grid 12) := box12112_11_gram309_run32Rows.map Grid.ofRows
private theorem box12112_11_gram309_run32_eq : (box12112_11_gram309_run0.bind (run row12112Orientation.signs 11 0x81528132825151bab1a5b563a1526532b1325132a2b8)) = box12112_11_gram309_run32 := by decide +kernel

private theorem box12112_11_gram309_run : box12112_11_gram308_left.bind (run row12112Orientation.signs 43 0x81528132825151bab1a5b563a1526532b1325132a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532b3875386b873b863b263b372b263b372b162863281327283b2637263865281526532613251322130) = box12112_11_gram309_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x81528132825151bab1a5b563a1526532b1325132a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532b3875386b873b863b263b372b263b372b162863281327283b2637263865281526532613251322130 box12112_11_gram309_run0_eq (box12112_11_gram309_run32_eq)

def box12112_11_gram309 : Tree 12 := .close 43 0x81528132825151bab1a5b563a1526532b1325132a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532b3875386b873b863b263b372b263b372b162863281327283b2637263865281526532613251322130
private theorem box12112_11_gram309_checked : box12112_11_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram309_run (by decide +kernel)

private def box12112_11_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram308_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130))).map Grid.toRows)
private def box12112_11_gram310_run0 : Option (Grid 12) := box12112_11_gram310_run0Rows.map Grid.ofRows
private theorem box12112_11_gram310_run0_eq : (box12112_11_gram308_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130)) = box12112_11_gram310_run0 := by decide +kernel

private theorem box12112_11_gram310_run : box12112_11_gram308_right.bind (run row12112Orientation.signs 6 0x927172838652813251322130) = box12112_11_gram310_run0 :=
  box12112_11_gram310_run0_eq

private def box12112_11_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram310_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram310_left : Option (Grid 12) := box12112_11_gram310_leftRows.map Grid.ofRows
private theorem box12112_11_gram310_left_eq : splitChild? row12112Orientation.signs box12112_11_gram310_run0 0 0 3 6 (1871769474066) false = box12112_11_gram310_left := by decide +kernel

private def box12112_11_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram310_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram310_right : Option (Grid 12) := box12112_11_gram310_rightRows.map Grid.ofRows
private theorem box12112_11_gram310_right_eq : splitChild? row12112Orientation.signs box12112_11_gram310_run0 0 0 3 6 (1871769474066) true = box12112_11_gram310_right := by decide +kernel

private def box12112_11_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram310_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b263906393628632653261326032))).map Grid.toRows)
private def box12112_11_gram311_run0 : Option (Grid 12) := box12112_11_gram311_run0Rows.map Grid.ofRows
private theorem box12112_11_gram311_run0_eq : (box12112_11_gram310_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b263906393628632653261326032)) = box12112_11_gram311_run0 := by decide +kernel

private def box12112_11_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram311_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_11_gram311_run32 : Option (Grid 12) := box12112_11_gram311_run32Rows.map Grid.ofRows
private theorem box12112_11_gram311_run32_eq : (box12112_11_gram311_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_11_gram311_run32 := by decide +kernel

private theorem box12112_11_gram311_run : box12112_11_gram310_left.bind (run row12112Orientation.signs 33 0xb263b372b263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b263906393628632653261326032) = box12112_11_gram311_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b263906393628632653261326032 box12112_11_gram311_run0_eq (box12112_11_gram311_run32_eq)

private def box12112_11_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram311_run32 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram311_left : Option (Grid 12) := box12112_11_gram311_leftRows.map Grid.ofRows
private theorem box12112_11_gram311_left_eq : splitChild? row12112Orientation.signs box12112_11_gram311_run32 0 0 2 8 (-101108986783526) false = box12112_11_gram311_left := by decide +kernel

private def box12112_11_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram311_run32 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram311_right : Option (Grid 12) := box12112_11_gram311_rightRows.map Grid.ofRows
private theorem box12112_11_gram311_right_eq : splitChild? row12112Orientation.signs box12112_11_gram311_run32 0 0 2 8 (-101108986783526) true = box12112_11_gram311_right := by decide +kernel

private def box12112_11_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram311_left.bind (run row12112Orientation.signs 23 0x8296928686b3b873b3729271b321b1a5b563b263b372b172a19472837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_11_gram312_run0 : Option (Grid 12) := box12112_11_gram312_run0Rows.map Grid.ofRows
private theorem box12112_11_gram312_run0_eq : (box12112_11_gram311_left.bind (run row12112Orientation.signs 23 0x8296928686b3b873b3729271b321b1a5b563b263b372b172a19472837183b2636582538291825182b37286328132)) = box12112_11_gram312_run0 := by decide +kernel

private theorem box12112_11_gram312_run : box12112_11_gram311_left.bind (run row12112Orientation.signs 23 0x8296928686b3b873b3729271b321b1a5b563b263b372b172a19472837183b2636582538291825182b37286328132) = box12112_11_gram312_run0 :=
  box12112_11_gram312_run0_eq

def box12112_11_gram312 : Tree 12 := .close 23 0x8296928686b3b873b3729271b321b1a5b563b263b372b172a19472837183b2636582538291825182b37286328132
private theorem box12112_11_gram312_checked : box12112_11_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram312_run (by decide +kernel)

private def box12112_11_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram311_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132))).map Grid.toRows)
private def box12112_11_gram313_run0 : Option (Grid 12) := box12112_11_gram313_run0Rows.map Grid.ofRows
private theorem box12112_11_gram313_run0_eq : (box12112_11_gram311_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132)) = box12112_11_gram313_run0 := by decide +kernel

private theorem box12112_11_gram313_run : box12112_11_gram311_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658253829182518286328132) = box12112_11_gram313_run0 :=
  box12112_11_gram313_run0_eq

def box12112_11_gram313 : Tree 12 := .close 11 0x21b7b1a5a1947283b563658253829182518286328132
private theorem box12112_11_gram313_checked : box12112_11_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram313_run (by decide +kernel)

def box12112_11_gram311 : Tree 12 := .split 33 0xb263b372b263b372b263b372b263b372b263b372b263b3728173b263b37271327283726376838690907190217063b16276839183b263906393628632653261326032 2 8 (-101108986783526) box12112_11_gram312 box12112_11_gram313
private theorem box12112_11_gram311_checked : box12112_11_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram311_run box12112_11_gram311_left_eq box12112_11_gram311_right_eq box12112_11_gram312_checked box12112_11_gram313_checked

private def box12112_11_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram310_right.bind (run row12112Orientation.signs 24 0xb263b372b263b3728173b263b3727132728372637683869090717063902176839183b2639362b1629062653261326032))).map Grid.toRows)
private def box12112_11_gram314_run0 : Option (Grid 12) := box12112_11_gram314_run0Rows.map Grid.ofRows
private theorem box12112_11_gram314_run0_eq : (box12112_11_gram310_right.bind (run row12112Orientation.signs 24 0xb263b372b263b3728173b263b3727132728372637683869090717063902176839183b2639362b1629062653261326032)) = box12112_11_gram314_run0 := by decide +kernel

private theorem box12112_11_gram314_run : box12112_11_gram310_right.bind (run row12112Orientation.signs 24 0xb263b372b263b3728173b263b3727132728372637683869090717063902176839183b2639362b1629062653261326032) = box12112_11_gram314_run0 :=
  box12112_11_gram314_run0_eq

private def box12112_11_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram314_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram314_left : Option (Grid 12) := box12112_11_gram314_leftRows.map Grid.ofRows
private theorem box12112_11_gram314_left_eq : splitChild? row12112Orientation.signs box12112_11_gram314_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram314_left := by decide +kernel

private def box12112_11_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram314_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram314_right : Option (Grid 12) := box12112_11_gram314_rightRows.map Grid.ofRows
private theorem box12112_11_gram314_right_eq : splitChild? row12112Orientation.signs box12112_11_gram314_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram314_right := by decide +kernel

private def box12112_11_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram314_left.bind (run row12112Orientation.signs 20 0x928686b3b873b3729271b321b1a5a19472837183b563b2636582538291825182b372b17286328132))).map Grid.toRows)
private def box12112_11_gram315_run0 : Option (Grid 12) := box12112_11_gram315_run0Rows.map Grid.ofRows
private theorem box12112_11_gram315_run0_eq : (box12112_11_gram314_left.bind (run row12112Orientation.signs 20 0x928686b3b873b3729271b321b1a5a19472837183b563b2636582538291825182b372b17286328132)) = box12112_11_gram315_run0 := by decide +kernel

private theorem box12112_11_gram315_run : box12112_11_gram314_left.bind (run row12112Orientation.signs 20 0x928686b3b873b3729271b321b1a5a19472837183b563b2636582538291825182b372b17286328132) = box12112_11_gram315_run0 :=
  box12112_11_gram315_run0_eq

def box12112_11_gram315 : Tree 12 := .close 20 0x928686b3b873b3729271b321b1a5a19472837183b563b2636582538291825182b372b17286328132
private theorem box12112_11_gram315_checked : box12112_11_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram315_run (by decide +kernel)

private def box12112_11_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram314_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132))).map Grid.toRows)
private def box12112_11_gram316_run0 : Option (Grid 12) := box12112_11_gram316_run0Rows.map Grid.ofRows
private theorem box12112_11_gram316_run0_eq : (box12112_11_gram314_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132)) = box12112_11_gram316_run0 := by decide +kernel

private theorem box12112_11_gram316_run : box12112_11_gram314_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132) = box12112_11_gram316_run0 :=
  box12112_11_gram316_run0_eq

def box12112_11_gram316 : Tree 12 := .close 10 0x21b7b1a5a19472837183b5635382918251828132
private theorem box12112_11_gram316_checked : box12112_11_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram316_run (by decide +kernel)

def box12112_11_gram314 : Tree 12 := .split 24 0xb263b372b263b3728173b263b3727132728372637683869090717063902176839183b2639362b1629062653261326032 2 8 (-101108986783526) box12112_11_gram315 box12112_11_gram316
private theorem box12112_11_gram314_checked : box12112_11_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram314_run box12112_11_gram314_left_eq box12112_11_gram314_right_eq box12112_11_gram315_checked box12112_11_gram316_checked

def box12112_11_gram310 : Tree 12 := .split 6 0x927172838652813251322130 3 6 (1871769474066) box12112_11_gram311 box12112_11_gram314
private theorem box12112_11_gram310_checked : box12112_11_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram308_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram310_run box12112_11_gram310_left_eq box12112_11_gram310_right_eq box12112_11_gram311_checked box12112_11_gram314_checked

def box12112_11_gram308 : Tree 12 := .split 0 0x0 2 3 (68690098786537) box12112_11_gram309 box12112_11_gram310
private theorem box12112_11_gram308_checked : box12112_11_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram307_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram308_run box12112_11_gram308_left_eq box12112_11_gram308_right_eq box12112_11_gram309_checked box12112_11_gram310_checked

private def box12112_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram307_right.bind (run row12112Orientation.signs 32 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873b563b26380636082b8326532b3875386b873b863b26380636532b387b873b863b387b873b863b3875386b873b863b376b1657683658261828632518286528132))).map Grid.toRows)
private def box12112_11_gram317_run0 : Option (Grid 12) := box12112_11_gram317_run0Rows.map Grid.ofRows
private theorem box12112_11_gram317_run0_eq : (box12112_11_gram307_right.bind (run row12112Orientation.signs 32 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873b563b26380636082b8326532b3875386b873b863b26380636532b387b873b863b387b873b863b3875386b873b863b376b1657683658261828632518286528132)) = box12112_11_gram317_run0 := by decide +kernel

private def box12112_11_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram317_run0.bind (run row12112Orientation.signs 32 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873))).map Grid.toRows)
private def box12112_11_gram317_run32 : Option (Grid 12) := box12112_11_gram317_run32Rows.map Grid.ofRows
private theorem box12112_11_gram317_run32_eq : (box12112_11_gram317_run0.bind (run row12112Orientation.signs 32 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873)) = box12112_11_gram317_run32 := by decide +kernel

private def box12112_11_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram317_run32.bind (run row12112Orientation.signs 5 0x54325481428184318421))).map Grid.toRows)
private def box12112_11_gram317_run64 : Option (Grid 12) := box12112_11_gram317_run64Rows.map Grid.ofRows
private theorem box12112_11_gram317_run64_eq : (box12112_11_gram317_run32.bind (run row12112Orientation.signs 5 0x54325481428184318421)) = box12112_11_gram317_run64 := by decide +kernel

private theorem box12112_11_gram317_run : box12112_11_gram307_right.bind (run row12112Orientation.signs 69 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873b563b26380636082b8326532b3875386b873b863b26380636532b387b873b863b387b873b863b3875386b873b863b376b1657683658261828632518286528132) = box12112_11_gram317_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873b563b26380636082b8326532b3875386b873b863b26380636532b387b873b863b387b873b863b3875386b873b863b376b1657683658261828632518286528132 box12112_11_gram317_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873 box12112_11_gram317_run32_eq (box12112_11_gram317_run64_eq))

def box12112_11_gram317 : Tree 12 := .close 69 0x54325481428184318421432181702130421051ba32b8538642a586b370b3b873b563b263b063658251826082a152b8326532b1328132513270812130a2b832b8b387a8b586b382b3b873b563b26380636082b8326532b3875386b873b863b26380636532b387b873b863b387b873b863b3875386b873b863b376b1657683658261828632518286528132
private theorem box12112_11_gram317_checked : box12112_11_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram317_run (by decide +kernel)

def box12112_11_gram307 : Tree 12 := .split 4 0x5120506365326032 2 8 (-89453929917239) box12112_11_gram308 box12112_11_gram317
private theorem box12112_11_gram307_checked : box12112_11_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram307_run box12112_11_gram307_left_eq box12112_11_gram307_right_eq box12112_11_gram308_checked box12112_11_gram317_checked

def box12112_11_gram287 : Tree 12 := .split 1 0x2130 3 6 (-10136038120407) box12112_11_gram288 box12112_11_gram307
private theorem box12112_11_gram287_checked : box12112_11_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram287_run box12112_11_gram287_left_eq box12112_11_gram287_right_eq box12112_11_gram288_checked box12112_11_gram307_checked

def box12112_11_gram281 : Tree 12 := .split 0 0x0 2 3 (52301262097530) box12112_11_gram282 box12112_11_gram287
private theorem box12112_11_gram281_checked : box12112_11_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram281_run box12112_11_gram281_left_eq box12112_11_gram281_right_eq box12112_11_gram282_checked box12112_11_gram287_checked

private def box12112_11_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram280_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_11_gram318_run0 : Option (Grid 12) := box12112_11_gram318_run0Rows.map Grid.ofRows
private theorem box12112_11_gram318_run0_eq : (box12112_11_gram280_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_11_gram318_run0 := by decide +kernel

private theorem box12112_11_gram318_run : box12112_11_gram280_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_11_gram318_run0 :=
  box12112_11_gram318_run0_eq

private def box12112_11_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram318_run0 0 0 2 3 (53028938999131) false).map Grid.toRows)
private def box12112_11_gram318_left : Option (Grid 12) := box12112_11_gram318_leftRows.map Grid.ofRows
private theorem box12112_11_gram318_left_eq : splitChild? row12112Orientation.signs box12112_11_gram318_run0 0 0 2 3 (53028938999131) false = box12112_11_gram318_left := by decide +kernel

private def box12112_11_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram318_run0 0 0 2 3 (53028938999131) true).map Grid.toRows)
private def box12112_11_gram318_right : Option (Grid 12) := box12112_11_gram318_rightRows.map Grid.ofRows
private theorem box12112_11_gram318_right_eq : splitChild? row12112Orientation.signs box12112_11_gram318_run0 0 0 2 3 (53028938999131) true = box12112_11_gram318_right := by decide +kernel

private def box12112_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram318_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_11_gram319_run0 : Option (Grid 12) := box12112_11_gram319_run0Rows.map Grid.ofRows
private theorem box12112_11_gram319_run0_eq : (box12112_11_gram318_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_11_gram319_run0 := by decide +kernel

private theorem box12112_11_gram319_run : box12112_11_gram318_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_11_gram319_run0 :=
  box12112_11_gram319_run0_eq

def box12112_11_gram319 : Tree 12 := .close 3 0x865286326532
private theorem box12112_11_gram319_checked : box12112_11_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram319_run (by decide +kernel)

private def box12112_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram318_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_11_gram320_run0 : Option (Grid 12) := box12112_11_gram320_run0Rows.map Grid.ofRows
private theorem box12112_11_gram320_run0_eq : (box12112_11_gram318_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_11_gram320_run0 := by decide +kernel

private theorem box12112_11_gram320_run : box12112_11_gram318_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_11_gram320_run0 :=
  box12112_11_gram320_run0_eq

def box12112_11_gram320 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_11_gram320_checked : box12112_11_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram320_run (by decide +kernel)

def box12112_11_gram318 : Tree 12 := .split 1 0x4285 2 3 (53028938999131) box12112_11_gram319 box12112_11_gram320
private theorem box12112_11_gram318_checked : box12112_11_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram318_run box12112_11_gram318_left_eq box12112_11_gram318_right_eq box12112_11_gram319_checked box12112_11_gram320_checked

def box12112_11_gram280 : Tree 12 := .split 1 0x6130 2 8 (-66143816184665) box12112_11_gram281 box12112_11_gram318
theorem box12112_11_gram280_checked : box12112_11_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram280_run box12112_11_gram280_left_eq box12112_11_gram280_right_eq box12112_11_gram281_checked box12112_11_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
