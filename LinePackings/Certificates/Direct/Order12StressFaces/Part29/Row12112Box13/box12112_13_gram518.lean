module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_13_gram518_run : box12112_13_gram517_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram517_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram517_left

private def box12112_13_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram517_left 0 0 3 6 (62615499902883) false).map Grid.toRows)
private def box12112_13_gram518_left : Option (Grid 12) := box12112_13_gram518_leftRows.map Grid.ofRows
private theorem box12112_13_gram518_left_eq : splitChild? row12112Orientation.signs box12112_13_gram517_left 0 0 3 6 (62615499902883) false = box12112_13_gram518_left := by decide +kernel

private def box12112_13_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram517_left 0 0 3 6 (62615499902883) true).map Grid.toRows)
private def box12112_13_gram518_right : Option (Grid 12) := box12112_13_gram518_rightRows.map Grid.ofRows
private theorem box12112_13_gram518_right_eq : splitChild? row12112Orientation.signs box12112_13_gram517_left 0 0 3 6 (62615499902883) true = box12112_13_gram518_right := by decide +kernel

private def box12112_13_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram518_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_13_gram519_run0 : Option (Grid 12) := box12112_13_gram519_run0Rows.map Grid.ofRows
private theorem box12112_13_gram519_run0_eq : (box12112_13_gram518_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_13_gram519_run0 := by decide +kernel

private theorem box12112_13_gram519_run : box12112_13_gram518_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_13_gram519_run0 :=
  box12112_13_gram519_run0_eq

private def box12112_13_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram519_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram519_left : Option (Grid 12) := box12112_13_gram519_leftRows.map Grid.ofRows
private theorem box12112_13_gram519_left_eq : splitChild? row12112Orientation.signs box12112_13_gram519_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram519_left := by decide +kernel

private def box12112_13_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram519_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram519_right : Option (Grid 12) := box12112_13_gram519_rightRows.map Grid.ofRows
private theorem box12112_13_gram519_right_eq : splitChild? row12112Orientation.signs box12112_13_gram519_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram519_right := by decide +kernel

private theorem box12112_13_gram520_run : box12112_13_gram519_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram519_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram519_left

private def box12112_13_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram519_left 0 0 2 3 (53331582826592) false).map Grid.toRows)
private def box12112_13_gram520_left : Option (Grid 12) := box12112_13_gram520_leftRows.map Grid.ofRows
private theorem box12112_13_gram520_left_eq : splitChild? row12112Orientation.signs box12112_13_gram519_left 0 0 2 3 (53331582826592) false = box12112_13_gram520_left := by decide +kernel

private def box12112_13_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram519_left 0 0 2 3 (53331582826592) true).map Grid.toRows)
private def box12112_13_gram520_right : Option (Grid 12) := box12112_13_gram520_rightRows.map Grid.ofRows
private theorem box12112_13_gram520_right_eq : splitChild? row12112Orientation.signs box12112_13_gram519_left 0 0 2 3 (53331582826592) true = box12112_13_gram520_right := by decide +kernel

private def box12112_13_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram520_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_13_gram521_run0 : Option (Grid 12) := box12112_13_gram521_run0Rows.map Grid.ofRows
private theorem box12112_13_gram521_run0_eq : (box12112_13_gram520_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_13_gram521_run0 := by decide +kernel

private theorem box12112_13_gram521_run : box12112_13_gram520_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_13_gram521_run0 :=
  box12112_13_gram521_run0_eq

private def box12112_13_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram521_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram521_left : Option (Grid 12) := box12112_13_gram521_leftRows.map Grid.ofRows
private theorem box12112_13_gram521_left_eq : splitChild? row12112Orientation.signs box12112_13_gram521_run0 0 0 3 6 (38655760805523) false = box12112_13_gram521_left := by decide +kernel

private def box12112_13_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram521_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram521_right : Option (Grid 12) := box12112_13_gram521_rightRows.map Grid.ofRows
private theorem box12112_13_gram521_right_eq : splitChild? row12112Orientation.signs box12112_13_gram521_run0 0 0 3 6 (38655760805523) true = box12112_13_gram521_right := by decide +kernel

private def box12112_13_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram521_left.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632))).map Grid.toRows)
private def box12112_13_gram522_run0 : Option (Grid 12) := box12112_13_gram522_run0Rows.map Grid.ofRows
private theorem box12112_13_gram522_run0_eq : (box12112_13_gram521_left.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632)) = box12112_13_gram522_run0 := by decide +kernel

private theorem box12112_13_gram522_run : box12112_13_gram521_left.bind (run row12112Orientation.signs 8 0x76b37683863263b7b376768363828632) = box12112_13_gram522_run0 :=
  box12112_13_gram522_run0_eq

def box12112_13_gram522 : Tree 12 := .close 8 0x76b37683863263b7b376768363828632
private theorem box12112_13_gram522_checked : box12112_13_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram522_run (by decide +kernel)

private def box12112_13_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram521_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_13_gram523_run0 : Option (Grid 12) := box12112_13_gram523_run0Rows.map Grid.ofRows
private theorem box12112_13_gram523_run0_eq : (box12112_13_gram521_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_13_gram523_run0 := by decide +kernel

private theorem box12112_13_gram523_run : box12112_13_gram521_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_13_gram523_run0 :=
  box12112_13_gram523_run0_eq

def box12112_13_gram523 : Tree 12 := .close 3 0x865286326532
private theorem box12112_13_gram523_checked : box12112_13_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram523_run (by decide +kernel)

def box12112_13_gram521 : Tree 12 := .split 2 0x86526532 3 6 (38655760805523) box12112_13_gram522 box12112_13_gram523
private theorem box12112_13_gram521_checked : box12112_13_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram521_run box12112_13_gram521_left_eq box12112_13_gram521_right_eq box12112_13_gram522_checked box12112_13_gram523_checked

private theorem box12112_13_gram524_run : box12112_13_gram520_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram520_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram520_right

private def box12112_13_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram520_right 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram524_left : Option (Grid 12) := box12112_13_gram524_leftRows.map Grid.ofRows
private theorem box12112_13_gram524_left_eq : splitChild? row12112Orientation.signs box12112_13_gram520_right 0 0 3 6 (38655760805523) false = box12112_13_gram524_left := by decide +kernel

private def box12112_13_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram520_right 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram524_right : Option (Grid 12) := box12112_13_gram524_rightRows.map Grid.ofRows
private theorem box12112_13_gram524_right_eq : splitChild? row12112Orientation.signs box12112_13_gram520_right 0 0 3 6 (38655760805523) true = box12112_13_gram524_right := by decide +kernel

private def box12112_13_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram524_left.bind (run row12112Orientation.signs 3 0x512050636032))).map Grid.toRows)
private def box12112_13_gram525_run0 : Option (Grid 12) := box12112_13_gram525_run0Rows.map Grid.ofRows
private theorem box12112_13_gram525_run0_eq : (box12112_13_gram524_left.bind (run row12112Orientation.signs 3 0x512050636032)) = box12112_13_gram525_run0 := by decide +kernel

private theorem box12112_13_gram525_run : box12112_13_gram524_left.bind (run row12112Orientation.signs 3 0x512050636032) = box12112_13_gram525_run0 :=
  box12112_13_gram525_run0_eq

private def box12112_13_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram525_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram525_left : Option (Grid 12) := box12112_13_gram525_leftRows.map Grid.ofRows
private theorem box12112_13_gram525_left_eq : splitChild? row12112Orientation.signs box12112_13_gram525_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram525_left := by decide +kernel

private def box12112_13_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram525_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram525_right : Option (Grid 12) := box12112_13_gram525_rightRows.map Grid.ofRows
private theorem box12112_13_gram525_right_eq : splitChild? row12112Orientation.signs box12112_13_gram525_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram525_right := by decide +kernel

private theorem box12112_13_gram526_run : box12112_13_gram525_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram525_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram525_left

private def box12112_13_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram525_left 0 0 2 3 (69694818071357) false).map Grid.toRows)
private def box12112_13_gram526_left : Option (Grid 12) := box12112_13_gram526_leftRows.map Grid.ofRows
private theorem box12112_13_gram526_left_eq : splitChild? row12112Orientation.signs box12112_13_gram525_left 0 0 2 3 (69694818071357) false = box12112_13_gram526_left := by decide +kernel

private def box12112_13_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram525_left 0 0 2 3 (69694818071357) true).map Grid.toRows)
private def box12112_13_gram526_right : Option (Grid 12) := box12112_13_gram526_rightRows.map Grid.ofRows
private theorem box12112_13_gram526_right_eq : splitChild? row12112Orientation.signs box12112_13_gram525_left 0 0 2 3 (69694818071357) true = box12112_13_gram526_right := by decide +kernel

private def box12112_13_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram526_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b27676837283726386327683b1628652653261322130))).map Grid.toRows)
private def box12112_13_gram527_run0 : Option (Grid 12) := box12112_13_gram527_run0Rows.map Grid.ofRows
private theorem box12112_13_gram527_run0_eq : (box12112_13_gram526_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b27676837283726386327683b1628652653261322130)) = box12112_13_gram527_run0 := by decide +kernel

private theorem box12112_13_gram527_run : box12112_13_gram526_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b27676837283726386327683b1628652653261322130) = box12112_13_gram527_run0 :=
  box12112_13_gram527_run0_eq

def box12112_13_gram527 : Tree 12 := .close 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b27676837283726386327683b1628652653261322130
private theorem box12112_13_gram527_checked : box12112_13_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram526_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram527_run (by decide +kernel)

private def box12112_13_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram526_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_13_gram528_run0 : Option (Grid 12) := box12112_13_gram528_run0Rows.map Grid.ofRows
private theorem box12112_13_gram528_run0_eq : (box12112_13_gram526_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_13_gram528_run0 := by decide +kernel

private theorem box12112_13_gram528_run : box12112_13_gram526_right.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_13_gram528_run0 :=
  box12112_13_gram528_run0_eq

private def box12112_13_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram528_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram528_left : Option (Grid 12) := box12112_13_gram528_leftRows.map Grid.ofRows
private theorem box12112_13_gram528_left_eq : splitChild? row12112Orientation.signs box12112_13_gram528_run0 0 0 3 6 (26675891256843) false = box12112_13_gram528_left := by decide +kernel

private def box12112_13_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram528_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram528_right : Option (Grid 12) := box12112_13_gram528_rightRows.map Grid.ofRows
private theorem box12112_13_gram528_right_eq : splitChild? row12112Orientation.signs box12112_13_gram528_run0 0 0 3 6 (26675891256843) true = box12112_13_gram528_right := by decide +kernel

private def box12112_13_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram528_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_13_gram529_run0 : Option (Grid 12) := box12112_13_gram529_run0Rows.map Grid.ofRows
private theorem box12112_13_gram529_run0_eq : (box12112_13_gram528_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_13_gram529_run0 := by decide +kernel

private theorem box12112_13_gram529_run : box12112_13_gram528_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_13_gram529_run0 :=
  box12112_13_gram529_run0_eq

private def box12112_13_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram529_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram529_left : Option (Grid 12) := box12112_13_gram529_leftRows.map Grid.ofRows
private theorem box12112_13_gram529_left_eq : splitChild? row12112Orientation.signs box12112_13_gram529_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram529_left := by decide +kernel

private def box12112_13_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram529_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram529_right : Option (Grid 12) := box12112_13_gram529_rightRows.map Grid.ofRows
private theorem box12112_13_gram529_right_eq : splitChild? row12112Orientation.signs box12112_13_gram529_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram529_right := by decide +kernel

private def box12112_13_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram529_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382))).map Grid.toRows)
private def box12112_13_gram530_run0 : Option (Grid 12) := box12112_13_gram530_run0Rows.map Grid.ofRows
private theorem box12112_13_gram530_run0_eq : (box12112_13_gram529_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382)) = box12112_13_gram530_run0 := by decide +kernel

private theorem box12112_13_gram530_run : box12112_13_gram529_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382) = box12112_13_gram530_run0 :=
  box12112_13_gram530_run0_eq

private def box12112_13_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram530_run0 0 0 2 3 (77876435693739) false).map Grid.toRows)
private def box12112_13_gram530_left : Option (Grid 12) := box12112_13_gram530_leftRows.map Grid.ofRows
private theorem box12112_13_gram530_left_eq : splitChild? row12112Orientation.signs box12112_13_gram530_run0 0 0 2 3 (77876435693739) false = box12112_13_gram530_left := by decide +kernel

private def box12112_13_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram530_run0 0 0 2 3 (77876435693739) true).map Grid.toRows)
private def box12112_13_gram530_right : Option (Grid 12) := box12112_13_gram530_rightRows.map Grid.ofRows
private theorem box12112_13_gram530_right_eq : splitChild? row12112Orientation.signs box12112_13_gram530_run0 0 0 2 3 (77876435693739) true = box12112_13_gram530_right := by decide +kernel

private def box12112_13_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram530_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130))).map Grid.toRows)
private def box12112_13_gram531_run0 : Option (Grid 12) := box12112_13_gram531_run0Rows.map Grid.ofRows
private theorem box12112_13_gram531_run0_eq : (box12112_13_gram530_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130)) = box12112_13_gram531_run0 := by decide +kernel

private theorem box12112_13_gram531_run : box12112_13_gram530_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130) = box12112_13_gram531_run0 :=
  box12112_13_gram531_run0_eq

def box12112_13_gram531 : Tree 12 := .close 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130
private theorem box12112_13_gram531_checked : box12112_13_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram530_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram531_run (by decide +kernel)

private def box12112_13_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram530_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372653272837183b2635382918251828132513292712130))).map Grid.toRows)
private def box12112_13_gram532_run0 : Option (Grid 12) := box12112_13_gram532_run0Rows.map Grid.ofRows
private theorem box12112_13_gram532_run0_eq : (box12112_13_gram530_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372653272837183b2635382918251828132513292712130)) = box12112_13_gram532_run0 := by decide +kernel

private theorem box12112_13_gram532_run : box12112_13_gram530_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b372653272837183b2635382918251828132513292712130) = box12112_13_gram532_run0 :=
  box12112_13_gram532_run0_eq

def box12112_13_gram532 : Tree 12 := .close 17 0x21b7b1a5a194b563b263b372653272837183b2635382918251828132513292712130
private theorem box12112_13_gram532_checked : box12112_13_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram532_run (by decide +kernel)

def box12112_13_gram530 : Tree 12 := .split 6 0x728575218152513272835382 2 3 (77876435693739) box12112_13_gram531 box12112_13_gram532
private theorem box12112_13_gram530_checked : box12112_13_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram530_run box12112_13_gram530_left_eq box12112_13_gram530_right_eq box12112_13_gram531_checked box12112_13_gram532_checked

private def box12112_13_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram529_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3725386b276a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_13_gram533_run0 : Option (Grid 12) := box12112_13_gram533_run0Rows.map Grid.ofRows
private theorem box12112_13_gram533_run0_eq : (box12112_13_gram529_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3725386b276a19476837283718365829182518286328132)) = box12112_13_gram533_run0 := by decide +kernel

private theorem box12112_13_gram533_run : box12112_13_gram529_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3725386b276a19476837283718365829182518286328132) = box12112_13_gram533_run0 :=
  box12112_13_gram533_run0_eq

def box12112_13_gram533 : Tree 12 := .close 16 0x21b7b1a5b563b263b3725386b276a19476837283718365829182518286328132
private theorem box12112_13_gram533_checked : box12112_13_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram529_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram533_run (by decide +kernel)

def box12112_13_gram529 : Tree 12 := .split 2 0x72637683 2 8 (-101878972027680) box12112_13_gram530 box12112_13_gram533
private theorem box12112_13_gram529_checked : box12112_13_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram529_run box12112_13_gram529_left_eq box12112_13_gram529_right_eq box12112_13_gram530_checked box12112_13_gram533_checked

private def box12112_13_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram528_right.bind (run row12112Orientation.signs 4 0x7263768386526532))).map Grid.toRows)
private def box12112_13_gram534_run0 : Option (Grid 12) := box12112_13_gram534_run0Rows.map Grid.ofRows
private theorem box12112_13_gram534_run0_eq : (box12112_13_gram528_right.bind (run row12112Orientation.signs 4 0x7263768386526532)) = box12112_13_gram534_run0 := by decide +kernel

private theorem box12112_13_gram534_run : box12112_13_gram528_right.bind (run row12112Orientation.signs 4 0x7263768386526532) = box12112_13_gram534_run0 :=
  box12112_13_gram534_run0_eq

private def box12112_13_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram534_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram534_left : Option (Grid 12) := box12112_13_gram534_leftRows.map Grid.ofRows
private theorem box12112_13_gram534_left_eq : splitChild? row12112Orientation.signs box12112_13_gram534_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram534_left := by decide +kernel

private def box12112_13_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram534_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram534_right : Option (Grid 12) := box12112_13_gram534_rightRows.map Grid.ofRows
private theorem box12112_13_gram534_right_eq : splitChild? row12112Orientation.signs box12112_13_gram534_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram534_right := by decide +kernel

private def box12112_13_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram534_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382))).map Grid.toRows)
private def box12112_13_gram535_run0 : Option (Grid 12) := box12112_13_gram535_run0Rows.map Grid.ofRows
private theorem box12112_13_gram535_run0_eq : (box12112_13_gram534_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382)) = box12112_13_gram535_run0 := by decide +kernel

private theorem box12112_13_gram535_run : box12112_13_gram534_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382) = box12112_13_gram535_run0 :=
  box12112_13_gram535_run0_eq

private def box12112_13_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram535_run0 0 0 2 3 (77876435693739) false).map Grid.toRows)
private def box12112_13_gram535_left : Option (Grid 12) := box12112_13_gram535_leftRows.map Grid.ofRows
private theorem box12112_13_gram535_left_eq : splitChild? row12112Orientation.signs box12112_13_gram535_run0 0 0 2 3 (77876435693739) false = box12112_13_gram535_left := by decide +kernel

private def box12112_13_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram535_run0 0 0 2 3 (77876435693739) true).map Grid.toRows)
private def box12112_13_gram535_right : Option (Grid 12) := box12112_13_gram535_rightRows.map Grid.ofRows
private theorem box12112_13_gram535_right_eq : splitChild? row12112Orientation.signs box12112_13_gram535_run0 0 0 2 3 (77876435693739) true = box12112_13_gram535_right := by decide +kernel

private def box12112_13_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram535_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130))).map Grid.toRows)
private def box12112_13_gram536_run0 : Option (Grid 12) := box12112_13_gram536_run0Rows.map Grid.ofRows
private theorem box12112_13_gram536_run0_eq : (box12112_13_gram535_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130)) = box12112_13_gram536_run0 := by decide +kernel

private theorem box12112_13_gram536_run : box12112_13_gram535_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130) = box12112_13_gram536_run0 :=
  box12112_13_gram536_run0_eq

def box12112_13_gram536 : Tree 12 := .close 10 0x8054846154615182863265328132613251322130
private theorem box12112_13_gram536_checked : box12112_13_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram535_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram536_run (by decide +kernel)

private def box12112_13_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram535_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b17265329271a251b276a1947683728391837183726353825182936286328132513292712130))).map Grid.toRows)
private def box12112_13_gram537_run0 : Option (Grid 12) := box12112_13_gram537_run0Rows.map Grid.ofRows
private theorem box12112_13_gram537_run0_eq : (box12112_13_gram535_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b17265329271a251b276a1947683728391837183726353825182936286328132513292712130)) = box12112_13_gram537_run0 := by decide +kernel

private theorem box12112_13_gram537_run : box12112_13_gram535_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b17265329271a251b276a1947683728391837183726353825182936286328132513292712130) = box12112_13_gram537_run0 :=
  box12112_13_gram537_run0_eq

def box12112_13_gram537 : Tree 12 := .close 24 0xb1a5a194b563a982b372b17265329271a251b276a1947683728391837183726353825182936286328132513292712130
private theorem box12112_13_gram537_checked : box12112_13_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram537_run (by decide +kernel)

def box12112_13_gram535 : Tree 12 := .split 6 0x768386528152653251325382 2 3 (77876435693739) box12112_13_gram536 box12112_13_gram537
private theorem box12112_13_gram535_checked : box12112_13_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram535_run box12112_13_gram535_left_eq box12112_13_gram535_right_eq box12112_13_gram536_checked box12112_13_gram537_checked

private def box12112_13_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram534_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b376a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_13_gram538_run0 : Option (Grid 12) := box12112_13_gram538_run0Rows.map Grid.ofRows
private theorem box12112_13_gram538_run0_eq : (box12112_13_gram534_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b376a194768372837183658253829182518286328132)) = box12112_13_gram538_run0 := by decide +kernel

private theorem box12112_13_gram538_run : box12112_13_gram534_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b376a194768372837183658253829182518286328132) = box12112_13_gram538_run0 :=
  box12112_13_gram538_run0_eq

def box12112_13_gram538 : Tree 12 := .close 15 0x21b7b1a5b563b263b376a194768372837183658253829182518286328132
private theorem box12112_13_gram538_checked : box12112_13_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram538_run (by decide +kernel)

def box12112_13_gram534 : Tree 12 := .split 4 0x7263768386526532 2 8 (-101878972027680) box12112_13_gram535 box12112_13_gram538
private theorem box12112_13_gram534_checked : box12112_13_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram528_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram534_run box12112_13_gram534_left_eq box12112_13_gram534_right_eq box12112_13_gram535_checked box12112_13_gram538_checked

def box12112_13_gram528 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (26675891256843) box12112_13_gram529 box12112_13_gram534
private theorem box12112_13_gram528_checked : box12112_13_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram526_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram528_run box12112_13_gram528_left_eq box12112_13_gram528_right_eq box12112_13_gram529_checked box12112_13_gram534_checked

def box12112_13_gram526 : Tree 12 := .split 0 0x0 2 3 (69694818071357) box12112_13_gram527 box12112_13_gram528
private theorem box12112_13_gram526_checked : box12112_13_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram525_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram526_run box12112_13_gram526_left_eq box12112_13_gram526_right_eq box12112_13_gram527_checked box12112_13_gram528_checked

private def box12112_13_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram525_right.bind (run row12112Orientation.signs 28 0x8194918284616480846581636182608286326532813261326480213054969586538692863286826380636582638260828063608286328652))).map Grid.toRows)
private def box12112_13_gram539_run0 : Option (Grid 12) := box12112_13_gram539_run0Rows.map Grid.ofRows
private theorem box12112_13_gram539_run0_eq : (box12112_13_gram525_right.bind (run row12112Orientation.signs 28 0x8194918284616480846581636182608286326532813261326480213054969586538692863286826380636582638260828063608286328652)) = box12112_13_gram539_run0 := by decide +kernel

private theorem box12112_13_gram539_run : box12112_13_gram525_right.bind (run row12112Orientation.signs 28 0x8194918284616480846581636182608286326532813261326480213054969586538692863286826380636582638260828063608286328652) = box12112_13_gram539_run0 :=
  box12112_13_gram539_run0_eq

def box12112_13_gram539 : Tree 12 := .close 28 0x8194918284616480846581636182608286326532813261326480213054969586538692863286826380636582638260828063608286328652
private theorem box12112_13_gram539_checked : box12112_13_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram539_run (by decide +kernel)

def box12112_13_gram525 : Tree 12 := .split 3 0x512050636032 2 8 (-90268420643306) box12112_13_gram526 box12112_13_gram539
private theorem box12112_13_gram525_checked : box12112_13_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram525_run box12112_13_gram525_left_eq box12112_13_gram525_right_eq box12112_13_gram526_checked box12112_13_gram539_checked

private def box12112_13_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram524_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032))).map Grid.toRows)
private def box12112_13_gram540_run0 : Option (Grid 12) := box12112_13_gram540_run0Rows.map Grid.ofRows
private theorem box12112_13_gram540_run0_eq : (box12112_13_gram524_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032)) = box12112_13_gram540_run0 := by decide +kernel

private theorem box12112_13_gram540_run : box12112_13_gram524_right.bind (run row12112Orientation.signs 8 0x7563726351207683b263506365326032) = box12112_13_gram540_run0 :=
  box12112_13_gram540_run0_eq

private def box12112_13_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram540_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram540_left : Option (Grid 12) := box12112_13_gram540_leftRows.map Grid.ofRows
private theorem box12112_13_gram540_left_eq : splitChild? row12112Orientation.signs box12112_13_gram540_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram540_left := by decide +kernel

private def box12112_13_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram540_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram540_right : Option (Grid 12) := box12112_13_gram540_rightRows.map Grid.ofRows
private theorem box12112_13_gram540_right_eq : splitChild? row12112Orientation.signs box12112_13_gram540_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram540_right := by decide +kernel

private def box12112_13_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram540_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_13_gram541_run0 : Option (Grid 12) := box12112_13_gram541_run0Rows.map Grid.ofRows
private theorem box12112_13_gram541_run0_eq : (box12112_13_gram540_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_13_gram541_run0 := by decide +kernel

private theorem box12112_13_gram541_run : box12112_13_gram540_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_13_gram541_run0 :=
  box12112_13_gram541_run0_eq

private def box12112_13_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram541_run0 0 0 2 3 (69694818071357) false).map Grid.toRows)
private def box12112_13_gram541_left : Option (Grid 12) := box12112_13_gram541_leftRows.map Grid.ofRows
private theorem box12112_13_gram541_left_eq : splitChild? row12112Orientation.signs box12112_13_gram541_run0 0 0 2 3 (69694818071357) false = box12112_13_gram541_left := by decide +kernel

private def box12112_13_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram541_run0 0 0 2 3 (69694818071357) true).map Grid.toRows)
private def box12112_13_gram541_right : Option (Grid 12) := box12112_13_gram541_rightRows.map Grid.ofRows
private theorem box12112_13_gram541_right_eq : splitChild? row12112Orientation.signs box12112_13_gram541_run0 0 0 2 3 (69694818071357) true = box12112_13_gram541_right := by decide +kernel

private def box12112_13_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram541_left.bind (run row12112Orientation.signs 32 0xb073b0636082b372703272b1b321b1a5a1947183b563b2637263816380635182b372b17291628632653281327132613251326032927176837283b263726391638163638253829362b16286526532613292712130))).map Grid.toRows)
private def box12112_13_gram542_run0 : Option (Grid 12) := box12112_13_gram542_run0Rows.map Grid.ofRows
private theorem box12112_13_gram542_run0_eq : (box12112_13_gram541_left.bind (run row12112Orientation.signs 32 0xb073b0636082b372703272b1b321b1a5a1947183b563b2637263816380635182b372b17291628632653281327132613251326032927176837283b263726391638163638253829362b16286526532613292712130)) = box12112_13_gram542_run0 := by decide +kernel

private def box12112_13_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram542_run0.bind (run row12112Orientation.signs 10 0xb073b0636082b372703272b1b321b1a5a1947183))).map Grid.toRows)
private def box12112_13_gram542_run32 : Option (Grid 12) := box12112_13_gram542_run32Rows.map Grid.ofRows
private theorem box12112_13_gram542_run32_eq : (box12112_13_gram542_run0.bind (run row12112Orientation.signs 10 0xb073b0636082b372703272b1b321b1a5a1947183)) = box12112_13_gram542_run32 := by decide +kernel

private theorem box12112_13_gram542_run : box12112_13_gram541_left.bind (run row12112Orientation.signs 42 0xb073b0636082b372703272b1b321b1a5a1947183b563b2637263816380635182b372b17291628632653281327132613251326032927176837283b263726391638163638253829362b16286526532613292712130) = box12112_13_gram542_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb073b0636082b372703272b1b321b1a5a1947183b563b2637263816380635182b372b17291628632653281327132613251326032927176837283b263726391638163638253829362b16286526532613292712130 box12112_13_gram542_run0_eq (box12112_13_gram542_run32_eq)

def box12112_13_gram542 : Tree 12 := .close 42 0xb073b0636082b372703272b1b321b1a5a1947183b563b2637263816380635182b372b17291628632653281327132613251326032927176837283b263726391638163638253829362b16286526532613292712130
private theorem box12112_13_gram542_checked : box12112_13_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram541_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram542_run (by decide +kernel)

private def box12112_13_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram541_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130))).map Grid.toRows)
private def box12112_13_gram543_run0 : Option (Grid 12) := box12112_13_gram543_run0Rows.map Grid.ofRows
private theorem box12112_13_gram543_run0_eq : (box12112_13_gram541_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130)) = box12112_13_gram543_run0 := by decide +kernel

private theorem box12112_13_gram543_run : box12112_13_gram541_right.bind (run row12112Orientation.signs 7 0x91639362b1628652613292712130) = box12112_13_gram543_run0 :=
  box12112_13_gram543_run0_eq

private def box12112_13_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram543_run0 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram543_left : Option (Grid 12) := box12112_13_gram543_leftRows.map Grid.ofRows
private theorem box12112_13_gram543_left_eq : splitChild? row12112Orientation.signs box12112_13_gram543_run0 0 0 3 6 (50635630354203) false = box12112_13_gram543_left := by decide +kernel

private def box12112_13_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram543_run0 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram543_right : Option (Grid 12) := box12112_13_gram543_rightRows.map Grid.ofRows
private theorem box12112_13_gram543_right_eq : splitChild? row12112Orientation.signs box12112_13_gram543_run0 0 0 3 6 (50635630354203) true = box12112_13_gram543_right := by decide +kernel

private def box12112_13_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram543_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_13_gram544_run0 : Option (Grid 12) := box12112_13_gram544_run0Rows.map Grid.ofRows
private theorem box12112_13_gram544_run0_eq : (box12112_13_gram543_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_13_gram544_run0 := by decide +kernel

private theorem box12112_13_gram544_run : box12112_13_gram543_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_13_gram544_run0 :=
  box12112_13_gram544_run0_eq

private def box12112_13_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram544_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram544_left : Option (Grid 12) := box12112_13_gram544_leftRows.map Grid.ofRows
private theorem box12112_13_gram544_left_eq : splitChild? row12112Orientation.signs box12112_13_gram544_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram544_left := by decide +kernel

private def box12112_13_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram544_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram544_right : Option (Grid 12) := box12112_13_gram544_rightRows.map Grid.ofRows
private theorem box12112_13_gram544_right_eq : splitChild? row12112Orientation.signs box12112_13_gram544_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram544_right := by decide +kernel

private def box12112_13_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram544_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382))).map Grid.toRows)
private def box12112_13_gram545_run0 : Option (Grid 12) := box12112_13_gram545_run0Rows.map Grid.ofRows
private theorem box12112_13_gram545_run0_eq : (box12112_13_gram544_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382)) = box12112_13_gram545_run0 := by decide +kernel

private theorem box12112_13_gram545_run : box12112_13_gram544_left.bind (run row12112Orientation.signs 6 0x728575218152513272835382) = box12112_13_gram545_run0 :=
  box12112_13_gram545_run0_eq

private def box12112_13_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram545_run0 0 0 2 3 (77876435693739) false).map Grid.toRows)
private def box12112_13_gram545_left : Option (Grid 12) := box12112_13_gram545_leftRows.map Grid.ofRows
private theorem box12112_13_gram545_left_eq : splitChild? row12112Orientation.signs box12112_13_gram545_run0 0 0 2 3 (77876435693739) false = box12112_13_gram545_left := by decide +kernel

private def box12112_13_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram545_run0 0 0 2 3 (77876435693739) true).map Grid.toRows)
private def box12112_13_gram545_right : Option (Grid 12) := box12112_13_gram545_rightRows.map Grid.ofRows
private theorem box12112_13_gram545_right_eq : splitChild? row12112Orientation.signs box12112_13_gram545_run0 0 0 2 3 (77876435693739) true = box12112_13_gram545_right := by decide +kernel

private def box12112_13_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram545_left.bind (run row12112Orientation.signs 22 0xb632b271b261b376b176b1a5a194768372837183b56353825182b172916286326532b1328132613251322130))).map Grid.toRows)
private def box12112_13_gram546_run0 : Option (Grid 12) := box12112_13_gram546_run0Rows.map Grid.ofRows
private theorem box12112_13_gram546_run0_eq : (box12112_13_gram545_left.bind (run row12112Orientation.signs 22 0xb632b271b261b376b176b1a5a194768372837183b56353825182b172916286326532b1328132613251322130)) = box12112_13_gram546_run0 := by decide +kernel

private theorem box12112_13_gram546_run : box12112_13_gram545_left.bind (run row12112Orientation.signs 22 0xb632b271b261b376b176b1a5a194768372837183b56353825182b172916286326532b1328132613251322130) = box12112_13_gram546_run0 :=
  box12112_13_gram546_run0_eq

def box12112_13_gram546 : Tree 12 := .close 22 0xb632b271b261b376b176b1a5a194768372837183b56353825182b172916286326532b1328132613251322130
private theorem box12112_13_gram546_checked : box12112_13_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram546_run (by decide +kernel)

private def box12112_13_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram545_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a982b372b1729271a251a194728391837183b2635382518293626532813251322130))).map Grid.toRows)
private def box12112_13_gram547_run0 : Option (Grid 12) := box12112_13_gram547_run0Rows.map Grid.ofRows
private theorem box12112_13_gram547_run0_eq : (box12112_13_gram545_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a982b372b1729271a251a194728391837183b2635382518293626532813251322130)) = box12112_13_gram547_run0 := by decide +kernel

private theorem box12112_13_gram547_run : box12112_13_gram545_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a982b372b1729271a251a194728391837183b2635382518293626532813251322130) = box12112_13_gram547_run0 :=
  box12112_13_gram547_run0_eq

def box12112_13_gram547 : Tree 12 := .close 20 0xb1a5a194b563a982b372b1729271a251a194728391837183b2635382518293626532813251322130
private theorem box12112_13_gram547_checked : box12112_13_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram547_run (by decide +kernel)

def box12112_13_gram545 : Tree 12 := .split 6 0x728575218152513272835382 2 3 (77876435693739) box12112_13_gram546 box12112_13_gram547
private theorem box12112_13_gram545_checked : box12112_13_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram544_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram545_run box12112_13_gram545_left_eq box12112_13_gram545_right_eq box12112_13_gram546_checked box12112_13_gram547_checked

private def box12112_13_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram544_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325386b276a1947683728365829182518286328132))).map Grid.toRows)
private def box12112_13_gram548_run0 : Option (Grid 12) := box12112_13_gram548_run0Rows.map Grid.ofRows
private theorem box12112_13_gram548_run0_eq : (box12112_13_gram544_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325386b276a1947683728365829182518286328132)) = box12112_13_gram548_run0 := by decide +kernel

private theorem box12112_13_gram548_run : box12112_13_gram544_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325386b276a1947683728365829182518286328132) = box12112_13_gram548_run0 :=
  box12112_13_gram548_run0_eq

def box12112_13_gram548 : Tree 12 := .close 16 0xb1a5b563b372b172653271325386b276a1947683728365829182518286328132
private theorem box12112_13_gram548_checked : box12112_13_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram548_run (by decide +kernel)

def box12112_13_gram544 : Tree 12 := .split 2 0x72637683 2 8 (-101878972027680) box12112_13_gram545 box12112_13_gram548
private theorem box12112_13_gram544_checked : box12112_13_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram544_run box12112_13_gram544_left_eq box12112_13_gram544_right_eq box12112_13_gram545_checked box12112_13_gram548_checked

private def box12112_13_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram543_right.bind (run row12112Orientation.signs 13 0x726370637285a19476837563b263816391628652653261326032))).map Grid.toRows)
private def box12112_13_gram549_run0 : Option (Grid 12) := box12112_13_gram549_run0Rows.map Grid.ofRows
private theorem box12112_13_gram549_run0_eq : (box12112_13_gram543_right.bind (run row12112Orientation.signs 13 0x726370637285a19476837563b263816391628652653261326032)) = box12112_13_gram549_run0 := by decide +kernel

private theorem box12112_13_gram549_run : box12112_13_gram543_right.bind (run row12112Orientation.signs 13 0x726370637285a19476837563b263816391628652653261326032) = box12112_13_gram549_run0 :=
  box12112_13_gram549_run0_eq

private def box12112_13_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram549_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram549_left : Option (Grid 12) := box12112_13_gram549_leftRows.map Grid.ofRows
private theorem box12112_13_gram549_left_eq : splitChild? row12112Orientation.signs box12112_13_gram549_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram549_left := by decide +kernel

private def box12112_13_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram549_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram549_right : Option (Grid 12) := box12112_13_gram549_rightRows.map Grid.ofRows
private theorem box12112_13_gram549_right_eq : splitChild? row12112Orientation.signs box12112_13_gram549_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram549_right := by decide +kernel

private def box12112_13_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram549_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37271327283513272857563))).map Grid.toRows)
private def box12112_13_gram550_run0 : Option (Grid 12) := box12112_13_gram550_run0Rows.map Grid.ofRows
private theorem box12112_13_gram550_run0_eq : (box12112_13_gram549_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37271327283513272857563)) = box12112_13_gram550_run0 := by decide +kernel

private theorem box12112_13_gram550_run : box12112_13_gram549_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b5635182b37281328173b263b37271327283513272857563) = box12112_13_gram550_run0 :=
  box12112_13_gram550_run0_eq

def box12112_13_gram550 : Tree 12 := .close 14 0x21b7b1a5b5635182b37281328173b263b37271327283513272857563
private theorem box12112_13_gram550_checked : box12112_13_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram550_run (by decide +kernel)

private def box12112_13_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram549_right.bind (run row12112Orientation.signs 18 0x21b7b276b1a5768372837183b5637263816365826382538261825182b372863281327280))).map Grid.toRows)
private def box12112_13_gram551_run0 : Option (Grid 12) := box12112_13_gram551_run0Rows.map Grid.ofRows
private theorem box12112_13_gram551_run0_eq : (box12112_13_gram549_right.bind (run row12112Orientation.signs 18 0x21b7b276b1a5768372837183b5637263816365826382538261825182b372863281327280)) = box12112_13_gram551_run0 := by decide +kernel

private theorem box12112_13_gram551_run : box12112_13_gram549_right.bind (run row12112Orientation.signs 18 0x21b7b276b1a5768372837183b5637263816365826382538261825182b372863281327280) = box12112_13_gram551_run0 :=
  box12112_13_gram551_run0_eq

def box12112_13_gram551 : Tree 12 := .close 18 0x21b7b276b1a5768372837183b5637263816365826382538261825182b372863281327280
private theorem box12112_13_gram551_checked : box12112_13_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram551_run (by decide +kernel)

def box12112_13_gram549 : Tree 12 := .split 13 0x726370637285a19476837563b263816391628652653261326032 2 8 (-101878972027680) box12112_13_gram550 box12112_13_gram551
private theorem box12112_13_gram549_checked : box12112_13_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram543_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram549_run box12112_13_gram549_left_eq box12112_13_gram549_right_eq box12112_13_gram550_checked box12112_13_gram551_checked

def box12112_13_gram543 : Tree 12 := .split 7 0x91639362b1628652613292712130 3 6 (50635630354203) box12112_13_gram544 box12112_13_gram549
private theorem box12112_13_gram543_checked : box12112_13_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram543_run box12112_13_gram543_left_eq box12112_13_gram543_right_eq box12112_13_gram544_checked box12112_13_gram549_checked

def box12112_13_gram541 : Tree 12 := .split 1 0x7285 2 3 (69694818071357) box12112_13_gram542 box12112_13_gram543
private theorem box12112_13_gram541_checked : box12112_13_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram541_run box12112_13_gram541_left_eq box12112_13_gram541_right_eq box12112_13_gram542_checked box12112_13_gram543_checked

private def box12112_13_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram540_right.bind (run row12112Orientation.signs 2 0x83628652))).map Grid.toRows)
private def box12112_13_gram552_run0 : Option (Grid 12) := box12112_13_gram552_run0Rows.map Grid.ofRows
private theorem box12112_13_gram552_run0_eq : (box12112_13_gram540_right.bind (run row12112Orientation.signs 2 0x83628652)) = box12112_13_gram552_run0 := by decide +kernel

private theorem box12112_13_gram552_run : box12112_13_gram540_right.bind (run row12112Orientation.signs 2 0x83628652) = box12112_13_gram552_run0 :=
  box12112_13_gram552_run0_eq

def box12112_13_gram552 : Tree 12 := .close 2 0x83628652
private theorem box12112_13_gram552_checked : box12112_13_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram552_run (by decide +kernel)

def box12112_13_gram540 : Tree 12 := .split 8 0x7563726351207683b263506365326032 2 8 (-90268420643306) box12112_13_gram541 box12112_13_gram552
private theorem box12112_13_gram540_checked : box12112_13_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram540_run box12112_13_gram540_left_eq box12112_13_gram540_right_eq box12112_13_gram541_checked box12112_13_gram552_checked

def box12112_13_gram524 : Tree 12 := .split 0 0x0 3 6 (38655760805523) box12112_13_gram525 box12112_13_gram540
private theorem box12112_13_gram524_checked : box12112_13_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram524_run box12112_13_gram524_left_eq box12112_13_gram524_right_eq box12112_13_gram525_checked box12112_13_gram540_checked

def box12112_13_gram520 : Tree 12 := .split 0 0x0 2 3 (53331582826592) box12112_13_gram521 box12112_13_gram524
private theorem box12112_13_gram520_checked : box12112_13_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram519_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram520_run box12112_13_gram520_left_eq box12112_13_gram520_right_eq box12112_13_gram521_checked box12112_13_gram524_checked

private def box12112_13_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram519_right.bind (run row12112Orientation.signs 3 0x826363828652))).map Grid.toRows)
private def box12112_13_gram553_run0 : Option (Grid 12) := box12112_13_gram553_run0Rows.map Grid.ofRows
private theorem box12112_13_gram553_run0_eq : (box12112_13_gram519_right.bind (run row12112Orientation.signs 3 0x826363828652)) = box12112_13_gram553_run0 := by decide +kernel

private theorem box12112_13_gram553_run : box12112_13_gram519_right.bind (run row12112Orientation.signs 3 0x826363828652) = box12112_13_gram553_run0 :=
  box12112_13_gram553_run0_eq

def box12112_13_gram553 : Tree 12 := .close 3 0x826363828652
private theorem box12112_13_gram553_checked : box12112_13_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram519_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram553_run (by decide +kernel)

def box12112_13_gram519 : Tree 12 := .split 3 0x613065326032 2 8 (-67047317874558) box12112_13_gram520 box12112_13_gram553
private theorem box12112_13_gram519_checked : box12112_13_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram518_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram519_run box12112_13_gram519_left_eq box12112_13_gram519_right_eq box12112_13_gram520_checked box12112_13_gram553_checked

private def box12112_13_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram518_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_13_gram554_run0 : Option (Grid 12) := box12112_13_gram554_run0Rows.map Grid.ofRows
private theorem box12112_13_gram554_run0_eq : (box12112_13_gram518_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_13_gram554_run0 := by decide +kernel

private theorem box12112_13_gram554_run : box12112_13_gram518_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_13_gram554_run0 :=
  box12112_13_gram554_run0_eq

private def box12112_13_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram554_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram554_left : Option (Grid 12) := box12112_13_gram554_leftRows.map Grid.ofRows
private theorem box12112_13_gram554_left_eq : splitChild? row12112Orientation.signs box12112_13_gram554_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram554_left := by decide +kernel

private def box12112_13_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram554_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram554_right : Option (Grid 12) := box12112_13_gram554_rightRows.map Grid.ofRows
private theorem box12112_13_gram554_right_eq : splitChild? row12112Orientation.signs box12112_13_gram554_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram554_right := by decide +kernel

private def box12112_13_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram554_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_13_gram555_run0 : Option (Grid 12) := box12112_13_gram555_run0Rows.map Grid.ofRows
private theorem box12112_13_gram555_run0_eq : (box12112_13_gram554_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_13_gram555_run0 := by decide +kernel

private theorem box12112_13_gram555_run : box12112_13_gram554_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_13_gram555_run0 :=
  box12112_13_gram555_run0_eq

private def box12112_13_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram555_run0 0 0 2 3 (53331582826592) false).map Grid.toRows)
private def box12112_13_gram555_left : Option (Grid 12) := box12112_13_gram555_leftRows.map Grid.ofRows
private theorem box12112_13_gram555_left_eq : splitChild? row12112Orientation.signs box12112_13_gram555_run0 0 0 2 3 (53331582826592) false = box12112_13_gram555_left := by decide +kernel

private def box12112_13_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram555_run0 0 0 2 3 (53331582826592) true).map Grid.toRows)
private def box12112_13_gram555_right : Option (Grid 12) := box12112_13_gram555_rightRows.map Grid.ofRows
private theorem box12112_13_gram555_right_eq : splitChild? row12112Orientation.signs box12112_13_gram555_run0 0 0 2 3 (53331582826592) true = box12112_13_gram555_right := by decide +kernel

private def box12112_13_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram555_left.bind (run row12112Orientation.signs 21 0x327676836382637286528632763276858265728372638632768572858265756386328265768386326532))).map Grid.toRows)
private def box12112_13_gram556_run0 : Option (Grid 12) := box12112_13_gram556_run0Rows.map Grid.ofRows
private theorem box12112_13_gram556_run0_eq : (box12112_13_gram555_left.bind (run row12112Orientation.signs 21 0x327676836382637286528632763276858265728372638632768572858265756386328265768386326532)) = box12112_13_gram556_run0 := by decide +kernel

private theorem box12112_13_gram556_run : box12112_13_gram555_left.bind (run row12112Orientation.signs 21 0x327676836382637286528632763276858265728372638632768572858265756386328265768386326532) = box12112_13_gram556_run0 :=
  box12112_13_gram556_run0_eq

def box12112_13_gram556 : Tree 12 := .close 21 0x327676836382637286528632763276858265728372638632768572858265756386328265768386326532
private theorem box12112_13_gram556_checked : box12112_13_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram555_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram556_run (by decide +kernel)

private def box12112_13_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram555_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_13_gram557_run0 : Option (Grid 12) := box12112_13_gram557_run0Rows.map Grid.ofRows
private theorem box12112_13_gram557_run0_eq : (box12112_13_gram555_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_13_gram557_run0 := by decide +kernel

private theorem box12112_13_gram557_run : box12112_13_gram555_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_13_gram557_run0 :=
  box12112_13_gram557_run0_eq

private def box12112_13_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram557_run0 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram557_left : Option (Grid 12) := box12112_13_gram557_leftRows.map Grid.ofRows
private theorem box12112_13_gram557_left_eq : splitChild? row12112Orientation.signs box12112_13_gram557_run0 0 0 3 6 (86575239000243) false = box12112_13_gram557_left := by decide +kernel

private def box12112_13_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram557_run0 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram557_right : Option (Grid 12) := box12112_13_gram557_rightRows.map Grid.ofRows
private theorem box12112_13_gram557_right_eq : splitChild? row12112Orientation.signs box12112_13_gram557_run0 0 0 3 6 (86575239000243) true = box12112_13_gram557_right := by decide +kernel

private def box12112_13_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram557_left.bind (run row12112Orientation.signs 4 0x5120768350636532))).map Grid.toRows)
private def box12112_13_gram558_run0 : Option (Grid 12) := box12112_13_gram558_run0Rows.map Grid.ofRows
private theorem box12112_13_gram558_run0_eq : (box12112_13_gram557_left.bind (run row12112Orientation.signs 4 0x5120768350636532)) = box12112_13_gram558_run0 := by decide +kernel

private theorem box12112_13_gram558_run : box12112_13_gram557_left.bind (run row12112Orientation.signs 4 0x5120768350636532) = box12112_13_gram558_run0 :=
  box12112_13_gram558_run0_eq

private def box12112_13_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram558_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram558_left : Option (Grid 12) := box12112_13_gram558_leftRows.map Grid.ofRows
private theorem box12112_13_gram558_left_eq : splitChild? row12112Orientation.signs box12112_13_gram558_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram558_left := by decide +kernel

private def box12112_13_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram558_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram558_right : Option (Grid 12) := box12112_13_gram558_rightRows.map Grid.ofRows
private theorem box12112_13_gram558_right_eq : splitChild? row12112Orientation.signs box12112_13_gram558_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram558_right := by decide +kernel

private theorem box12112_13_gram559_run : box12112_13_gram558_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram558_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram558_left

private def box12112_13_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram558_left 0 0 2 3 (69694818071357) false).map Grid.toRows)
private def box12112_13_gram559_left : Option (Grid 12) := box12112_13_gram559_leftRows.map Grid.ofRows
private theorem box12112_13_gram559_left_eq : splitChild? row12112Orientation.signs box12112_13_gram558_left 0 0 2 3 (69694818071357) false = box12112_13_gram559_left := by decide +kernel

private def box12112_13_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram558_left 0 0 2 3 (69694818071357) true).map Grid.toRows)
private def box12112_13_gram559_right : Option (Grid 12) := box12112_13_gram559_rightRows.map Grid.ofRows
private theorem box12112_13_gram559_right_eq : splitChild? row12112Orientation.signs box12112_13_gram558_left 0 0 2 3 (69694818071357) true = box12112_13_gram559_right := by decide +kernel

private def box12112_13_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram559_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_13_gram560_run0 : Option (Grid 12) := box12112_13_gram560_run0Rows.map Grid.ofRows
private theorem box12112_13_gram560_run0_eq : (box12112_13_gram559_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_13_gram560_run0 := by decide +kernel

private theorem box12112_13_gram560_run : box12112_13_gram559_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_13_gram560_run0 :=
  box12112_13_gram560_run0_eq

def box12112_13_gram560 : Tree 12 := .close 3 0x865286326532
private theorem box12112_13_gram560_checked : box12112_13_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram559_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram560_run (by decide +kernel)

private def box12112_13_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram559_right.bind (run row12112Orientation.signs 10 0x42109271b160728575637263b063613251322130))).map Grid.toRows)
private def box12112_13_gram561_run0 : Option (Grid 12) := box12112_13_gram561_run0Rows.map Grid.ofRows
private theorem box12112_13_gram561_run0_eq : (box12112_13_gram559_right.bind (run row12112Orientation.signs 10 0x42109271b160728575637263b063613251322130)) = box12112_13_gram561_run0 := by decide +kernel

private theorem box12112_13_gram561_run : box12112_13_gram559_right.bind (run row12112Orientation.signs 10 0x42109271b160728575637263b063613251322130) = box12112_13_gram561_run0 :=
  box12112_13_gram561_run0_eq

private def box12112_13_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram561_run0 0 0 3 6 (74595369451563) false).map Grid.toRows)
private def box12112_13_gram561_left : Option (Grid 12) := box12112_13_gram561_leftRows.map Grid.ofRows
private theorem box12112_13_gram561_left_eq : splitChild? row12112Orientation.signs box12112_13_gram561_run0 0 0 3 6 (74595369451563) false = box12112_13_gram561_left := by decide +kernel

private def box12112_13_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram561_run0 0 0 3 6 (74595369451563) true).map Grid.toRows)
private def box12112_13_gram561_right : Option (Grid 12) := box12112_13_gram561_rightRows.map Grid.ofRows
private theorem box12112_13_gram561_right_eq : splitChild? row12112Orientation.signs box12112_13_gram561_run0 0 0 3 6 (74595369451563) true = box12112_13_gram561_right := by decide +kernel

private def box12112_13_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram561_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a152b432a2b143914210b1a5b563b263b372b17293627132927140317283b263b372439172857563b2637263a19476839362916265326132))).map Grid.toRows)
private def box12112_13_gram562_run0 : Option (Grid 12) := box12112_13_gram562_run0Rows.map Grid.ofRows
private theorem box12112_13_gram562_run0_eq : (box12112_13_gram561_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a152b432a2b143914210b1a5b563b263b372b17293627132927140317283b263b372439172857563b2637263a19476839362916265326132)) = box12112_13_gram562_run0 := by decide +kernel

private theorem box12112_13_gram562_run : box12112_13_gram561_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a152b432a2b143914210b1a5b563b263b372b17293627132927140317283b263b372439172857563b2637263a19476839362916265326132) = box12112_13_gram562_run0 :=
  box12112_13_gram562_run0_eq

def box12112_13_gram562 : Tree 12 := .close 30 0x21b7b1a4a152b432a2b143914210b1a5b563b263b372b17293627132927140317283b263b372439172857563b2637263a19476839362916265326132
private theorem box12112_13_gram562_checked : box12112_13_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram561_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram562_run (by decide +kernel)

private def box12112_13_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram561_right.bind (run row12112Orientation.signs 32 0xb142b43242b1432142104296b1a5b563b263b372b172713264307283b263b3724031432172857563b2637263b37243917285a19476837563b26393629162653261326032))).map Grid.toRows)
private def box12112_13_gram563_run0 : Option (Grid 12) := box12112_13_gram563_run0Rows.map Grid.ofRows
private theorem box12112_13_gram563_run0_eq : (box12112_13_gram561_right.bind (run row12112Orientation.signs 32 0xb142b43242b1432142104296b1a5b563b263b372b172713264307283b263b3724031432172857563b2637263b37243917285a19476837563b26393629162653261326032)) = box12112_13_gram563_run0 := by decide +kernel

private def box12112_13_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram563_run0.bind (run row12112Orientation.signs 2 0xb142b432))).map Grid.toRows)
private def box12112_13_gram563_run32 : Option (Grid 12) := box12112_13_gram563_run32Rows.map Grid.ofRows
private theorem box12112_13_gram563_run32_eq : (box12112_13_gram563_run0.bind (run row12112Orientation.signs 2 0xb142b432)) = box12112_13_gram563_run32 := by decide +kernel

private theorem box12112_13_gram563_run : box12112_13_gram561_right.bind (run row12112Orientation.signs 34 0xb142b43242b1432142104296b1a5b563b263b372b172713264307283b263b3724031432172857563b2637263b37243917285a19476837563b26393629162653261326032) = box12112_13_gram563_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb142b43242b1432142104296b1a5b563b263b372b172713264307283b263b3724031432172857563b2637263b37243917285a19476837563b26393629162653261326032 box12112_13_gram563_run0_eq (box12112_13_gram563_run32_eq)

def box12112_13_gram563 : Tree 12 := .close 34 0xb142b43242b1432142104296b1a5b563b263b372b172713264307283b263b3724031432172857563b2637263b37243917285a19476837563b26393629162653261326032
private theorem box12112_13_gram563_checked : box12112_13_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram563_run (by decide +kernel)

def box12112_13_gram561 : Tree 12 := .split 10 0x42109271b160728575637263b063613251322130 3 6 (74595369451563) box12112_13_gram562 box12112_13_gram563
private theorem box12112_13_gram561_checked : box12112_13_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram559_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram561_run box12112_13_gram561_left_eq box12112_13_gram561_right_eq box12112_13_gram562_checked box12112_13_gram563_checked

def box12112_13_gram559 : Tree 12 := .split 0 0x0 2 3 (69694818071357) box12112_13_gram560 box12112_13_gram561
private theorem box12112_13_gram559_checked : box12112_13_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram558_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram559_run box12112_13_gram559_left_eq box12112_13_gram559_right_eq box12112_13_gram560_checked box12112_13_gram561_checked

private def box12112_13_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram558_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_13_gram564_run0 : Option (Grid 12) := box12112_13_gram564_run0Rows.map Grid.ofRows
private theorem box12112_13_gram564_run0_eq : (box12112_13_gram558_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_13_gram564_run0 := by decide +kernel

private theorem box12112_13_gram564_run : box12112_13_gram558_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_13_gram564_run0 :=
  box12112_13_gram564_run0_eq

def box12112_13_gram564 : Tree 12 := .close 2 0x86528632
private theorem box12112_13_gram564_checked : box12112_13_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram558_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram564_run (by decide +kernel)

def box12112_13_gram558 : Tree 12 := .split 4 0x5120768350636532 2 8 (-90268420643306) box12112_13_gram559 box12112_13_gram564
private theorem box12112_13_gram558_checked : box12112_13_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram558_run box12112_13_gram558_left_eq box12112_13_gram558_right_eq box12112_13_gram559_checked box12112_13_gram564_checked

private def box12112_13_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram557_right.bind (run row12112Orientation.signs 10 0xb12051207683b2637263b0635063865265326032))).map Grid.toRows)
private def box12112_13_gram565_run0 : Option (Grid 12) := box12112_13_gram565_run0Rows.map Grid.ofRows
private theorem box12112_13_gram565_run0_eq : (box12112_13_gram557_right.bind (run row12112Orientation.signs 10 0xb12051207683b2637263b0635063865265326032)) = box12112_13_gram565_run0 := by decide +kernel

private theorem box12112_13_gram565_run : box12112_13_gram557_right.bind (run row12112Orientation.signs 10 0xb12051207683b2637263b0635063865265326032) = box12112_13_gram565_run0 :=
  box12112_13_gram565_run0_eq

private def box12112_13_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram565_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram565_left : Option (Grid 12) := box12112_13_gram565_leftRows.map Grid.ofRows
private theorem box12112_13_gram565_left_eq : splitChild? row12112Orientation.signs box12112_13_gram565_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram565_left := by decide +kernel

private def box12112_13_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram565_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram565_right : Option (Grid 12) := box12112_13_gram565_rightRows.map Grid.ofRows
private theorem box12112_13_gram565_right_eq : splitChild? row12112Orientation.signs box12112_13_gram565_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram565_right := by decide +kernel

private theorem box12112_13_gram566_run : box12112_13_gram565_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram565_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram565_left

private def box12112_13_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram565_left 0 0 2 3 (69694818071357) false).map Grid.toRows)
private def box12112_13_gram566_left : Option (Grid 12) := box12112_13_gram566_leftRows.map Grid.ofRows
private theorem box12112_13_gram566_left_eq : splitChild? row12112Orientation.signs box12112_13_gram565_left 0 0 2 3 (69694818071357) false = box12112_13_gram566_left := by decide +kernel

private def box12112_13_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram565_left 0 0 2 3 (69694818071357) true).map Grid.toRows)
private def box12112_13_gram566_right : Option (Grid 12) := box12112_13_gram566_rightRows.map Grid.ofRows
private theorem box12112_13_gram566_right_eq : splitChild? row12112Orientation.signs box12112_13_gram565_left 0 0 2 3 (69694818071357) true = box12112_13_gram566_right := by decide +kernel

private def box12112_13_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram566_left.bind (run row12112Orientation.signs 4 0x8062863280326032))).map Grid.toRows)
private def box12112_13_gram567_run0 : Option (Grid 12) := box12112_13_gram567_run0Rows.map Grid.ofRows
private theorem box12112_13_gram567_run0_eq : (box12112_13_gram566_left.bind (run row12112Orientation.signs 4 0x8062863280326032)) = box12112_13_gram567_run0 := by decide +kernel

private theorem box12112_13_gram567_run : box12112_13_gram566_left.bind (run row12112Orientation.signs 4 0x8062863280326032) = box12112_13_gram567_run0 :=
  box12112_13_gram567_run0_eq

def box12112_13_gram567 : Tree 12 := .close 4 0x8062863280326032
private theorem box12112_13_gram567_checked : box12112_13_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram566_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram567_run (by decide +kernel)

private def box12112_13_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram566_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372b362936276327283b263b372b3624031a7217285b263b37243919271a25175217285a19471837563b2637263b362936291628162815265326132513292712130))).map Grid.toRows)
private def box12112_13_gram568_run0 : Option (Grid 12) := box12112_13_gram568_run0Rows.map Grid.ofRows
private theorem box12112_13_gram568_run0_eq : (box12112_13_gram566_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372b362936276327283b263b372b3624031a7217285b263b37243919271a25175217285a19471837563b2637263b362936291628162815265326132513292712130)) = box12112_13_gram568_run0 := by decide +kernel

private def box12112_13_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram568_run0.bind (run row12112Orientation.signs 16 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372))).map Grid.toRows)
private def box12112_13_gram568_run32 : Option (Grid 12) := box12112_13_gram568_run32Rows.map Grid.ofRows
private theorem box12112_13_gram568_run32_eq : (box12112_13_gram568_run0.bind (run row12112Orientation.signs 16 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372)) = box12112_13_gram568_run32 := by decide +kernel

private theorem box12112_13_gram568_run : box12112_13_gram566_right.bind (run row12112Orientation.signs 48 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372b362936276327283b263b372b3624031a7217285b263b37243919271a25175217285a19471837563b2637263b362936291628162815265326132513292712130) = box12112_13_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372b362936276327283b263b372b3624031a7217285b263b37243919271a25175217285a19471837563b2637263b362936291628162815265326132513292712130 box12112_13_gram568_run0_eq (box12112_13_gram568_run32_eq)

def box12112_13_gram568 : Tree 12 := .close 48 0xb1a4a194a982b172a152b4327132439192714210a2b793b6b97672b3b263b372b362936276327283b263b372b3624031a7217285b263b37243919271a25175217285a19471837563b2637263b362936291628162815265326132513292712130
private theorem box12112_13_gram568_checked : box12112_13_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram568_run (by decide +kernel)

def box12112_13_gram566 : Tree 12 := .split 0 0x0 2 3 (69694818071357) box12112_13_gram567 box12112_13_gram568
private theorem box12112_13_gram566_checked : box12112_13_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram565_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram566_run box12112_13_gram566_left_eq box12112_13_gram566_right_eq box12112_13_gram567_checked box12112_13_gram568_checked

private def box12112_13_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram565_right.bind (run row12112Orientation.signs 3 0x806286328620))).map Grid.toRows)
private def box12112_13_gram569_run0 : Option (Grid 12) := box12112_13_gram569_run0Rows.map Grid.ofRows
private theorem box12112_13_gram569_run0_eq : (box12112_13_gram565_right.bind (run row12112Orientation.signs 3 0x806286328620)) = box12112_13_gram569_run0 := by decide +kernel

private theorem box12112_13_gram569_run : box12112_13_gram565_right.bind (run row12112Orientation.signs 3 0x806286328620) = box12112_13_gram569_run0 :=
  box12112_13_gram569_run0_eq

def box12112_13_gram569 : Tree 12 := .close 3 0x806286328620
private theorem box12112_13_gram569_checked : box12112_13_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram569_run (by decide +kernel)

def box12112_13_gram565 : Tree 12 := .split 10 0xb12051207683b2637263b0635063865265326032 2 8 (-90268420643306) box12112_13_gram566 box12112_13_gram569
private theorem box12112_13_gram565_checked : box12112_13_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram557_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram565_run box12112_13_gram565_left_eq box12112_13_gram565_right_eq box12112_13_gram566_checked box12112_13_gram569_checked

def box12112_13_gram557 : Tree 12 := .split 1 0x6032 3 6 (86575239000243) box12112_13_gram558 box12112_13_gram565
private theorem box12112_13_gram557_checked : box12112_13_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram555_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram557_run box12112_13_gram557_left_eq box12112_13_gram557_right_eq box12112_13_gram558_checked box12112_13_gram565_checked

def box12112_13_gram555 : Tree 12 := .split 1 0x6582 2 3 (53331582826592) box12112_13_gram556 box12112_13_gram557
private theorem box12112_13_gram555_checked : box12112_13_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram554_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram555_run box12112_13_gram555_left_eq box12112_13_gram555_right_eq box12112_13_gram556_checked box12112_13_gram557_checked

private def box12112_13_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram554_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_13_gram570_run0 : Option (Grid 12) := box12112_13_gram570_run0Rows.map Grid.ofRows
private theorem box12112_13_gram570_run0_eq : (box12112_13_gram554_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_13_gram570_run0 := by decide +kernel

private theorem box12112_13_gram570_run : box12112_13_gram554_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_13_gram570_run0 :=
  box12112_13_gram570_run0_eq

private def box12112_13_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram570_run0 0 0 2 3 (53331582826592) false).map Grid.toRows)
private def box12112_13_gram570_left : Option (Grid 12) := box12112_13_gram570_leftRows.map Grid.ofRows
private theorem box12112_13_gram570_left_eq : splitChild? row12112Orientation.signs box12112_13_gram570_run0 0 0 2 3 (53331582826592) false = box12112_13_gram570_left := by decide +kernel

private def box12112_13_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram570_run0 0 0 2 3 (53331582826592) true).map Grid.toRows)
private def box12112_13_gram570_right : Option (Grid 12) := box12112_13_gram570_rightRows.map Grid.ofRows
private theorem box12112_13_gram570_right_eq : splitChild? row12112Orientation.signs box12112_13_gram570_run0 0 0 2 3 (53331582826592) true = box12112_13_gram570_right := by decide +kernel

private def box12112_13_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram570_left.bind (run row12112Orientation.signs 6 0x327676837283726363528632))).map Grid.toRows)
private def box12112_13_gram571_run0 : Option (Grid 12) := box12112_13_gram571_run0Rows.map Grid.ofRows
private theorem box12112_13_gram571_run0_eq : (box12112_13_gram570_left.bind (run row12112Orientation.signs 6 0x327676837283726363528632)) = box12112_13_gram571_run0 := by decide +kernel

private theorem box12112_13_gram571_run : box12112_13_gram570_left.bind (run row12112Orientation.signs 6 0x327676837283726363528632) = box12112_13_gram571_run0 :=
  box12112_13_gram571_run0_eq

def box12112_13_gram571 : Tree 12 := .close 6 0x327676837283726363528632
private theorem box12112_13_gram571_checked : box12112_13_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram570_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram571_run (by decide +kernel)

private def box12112_13_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram570_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_13_gram572_run0 : Option (Grid 12) := box12112_13_gram572_run0Rows.map Grid.ofRows
private theorem box12112_13_gram572_run0_eq : (box12112_13_gram570_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_13_gram572_run0 := by decide +kernel

private theorem box12112_13_gram572_run : box12112_13_gram570_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_13_gram572_run0 :=
  box12112_13_gram572_run0_eq

def box12112_13_gram572 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_13_gram572_checked : box12112_13_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram570_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram572_run (by decide +kernel)

def box12112_13_gram570 : Tree 12 := .split 2 0x72856582 2 3 (53331582826592) box12112_13_gram571 box12112_13_gram572
private theorem box12112_13_gram570_checked : box12112_13_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram554_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram570_run box12112_13_gram570_left_eq box12112_13_gram570_right_eq box12112_13_gram571_checked box12112_13_gram572_checked

def box12112_13_gram554 : Tree 12 := .split 2 0x61308673 2 8 (-67047317874558) box12112_13_gram555 box12112_13_gram570
private theorem box12112_13_gram554_checked : box12112_13_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram518_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram554_run box12112_13_gram554_left_eq box12112_13_gram554_right_eq box12112_13_gram555_checked box12112_13_gram570_checked

def box12112_13_gram518 : Tree 12 := .split 0 0x0 3 6 (62615499902883) box12112_13_gram519 box12112_13_gram554
theorem box12112_13_gram518_checked : box12112_13_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram518_run box12112_13_gram518_left_eq box12112_13_gram518_right_eq box12112_13_gram519_checked box12112_13_gram554_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
