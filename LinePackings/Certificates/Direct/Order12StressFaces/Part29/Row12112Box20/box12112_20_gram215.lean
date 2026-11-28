module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram214_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
private def box12112_20_gram215_run0 : Option (Grid 12) := box12112_20_gram215_run0Rows.map Grid.ofRows
private theorem box12112_20_gram215_run0_eq : (box12112_20_gram214_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_20_gram215_run0 := by decide +kernel

private theorem box12112_20_gram215_run : box12112_20_gram214_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_20_gram215_run0 :=
  box12112_20_gram215_run0_eq

private def box12112_20_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram215_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram215_left : Option (Grid 12) := box12112_20_gram215_leftRows.map Grid.ofRows
private theorem box12112_20_gram215_left_eq : splitChild? row12112Orientation.signs box12112_20_gram215_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram215_left := by decide +kernel

private def box12112_20_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram215_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram215_right : Option (Grid 12) := box12112_20_gram215_rightRows.map Grid.ofRows
private theorem box12112_20_gram215_right_eq : splitChild? row12112Orientation.signs box12112_20_gram215_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram215_right := by decide +kernel

private theorem box12112_20_gram216_run : box12112_20_gram215_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram215_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram215_left

private def box12112_20_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram215_left 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram216_left : Option (Grid 12) := box12112_20_gram216_leftRows.map Grid.ofRows
private theorem box12112_20_gram216_left_eq : splitChild? row12112Orientation.signs box12112_20_gram215_left 0 0 2 3 (37750531277426) false = box12112_20_gram216_left := by decide +kernel

private def box12112_20_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram215_left 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram216_right : Option (Grid 12) := box12112_20_gram216_rightRows.map Grid.ofRows
private theorem box12112_20_gram216_right_eq : splitChild? row12112Orientation.signs box12112_20_gram215_left 0 0 2 3 (37750531277426) true = box12112_20_gram216_right := by decide +kernel

private def box12112_20_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram216_left.bind (run row12112Orientation.signs 4 0x7683728386526532))).map Grid.toRows)
private def box12112_20_gram217_run0 : Option (Grid 12) := box12112_20_gram217_run0Rows.map Grid.ofRows
private theorem box12112_20_gram217_run0_eq : (box12112_20_gram216_left.bind (run row12112Orientation.signs 4 0x7683728386526532)) = box12112_20_gram217_run0 := by decide +kernel

private theorem box12112_20_gram217_run : box12112_20_gram216_left.bind (run row12112Orientation.signs 4 0x7683728386526532) = box12112_20_gram217_run0 :=
  box12112_20_gram217_run0_eq

private def box12112_20_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram217_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram217_left : Option (Grid 12) := box12112_20_gram217_leftRows.map Grid.ofRows
private theorem box12112_20_gram217_left_eq : splitChild? row12112Orientation.signs box12112_20_gram217_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram217_left := by decide +kernel

private def box12112_20_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram217_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram217_right : Option (Grid 12) := box12112_20_gram217_rightRows.map Grid.ofRows
private theorem box12112_20_gram217_right_eq : splitChild? row12112Orientation.signs box12112_20_gram217_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram217_right := by decide +kernel

private def box12112_20_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram217_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_20_gram218_run0 : Option (Grid 12) := box12112_20_gram218_run0Rows.map Grid.ofRows
private theorem box12112_20_gram218_run0_eq : (box12112_20_gram217_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_20_gram218_run0 := by decide +kernel

private theorem box12112_20_gram218_run : box12112_20_gram217_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_20_gram218_run0 :=
  box12112_20_gram218_run0_eq

private def box12112_20_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram218_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram218_left : Option (Grid 12) := box12112_20_gram218_leftRows.map Grid.ofRows
private theorem box12112_20_gram218_left_eq : splitChild? row12112Orientation.signs box12112_20_gram218_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram218_left := by decide +kernel

private def box12112_20_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram218_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram218_right : Option (Grid 12) := box12112_20_gram218_rightRows.map Grid.ofRows
private theorem box12112_20_gram218_right_eq : splitChild? row12112Orientation.signs box12112_20_gram218_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram218_right := by decide +kernel

private def box12112_20_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram218_left.bind (run row12112Orientation.signs 3 0x728575327283))).map Grid.toRows)
private def box12112_20_gram219_run0 : Option (Grid 12) := box12112_20_gram219_run0Rows.map Grid.ofRows
private theorem box12112_20_gram219_run0_eq : (box12112_20_gram218_left.bind (run row12112Orientation.signs 3 0x728575327283)) = box12112_20_gram219_run0 := by decide +kernel

private theorem box12112_20_gram219_run : box12112_20_gram218_left.bind (run row12112Orientation.signs 3 0x728575327283) = box12112_20_gram219_run0 :=
  box12112_20_gram219_run0_eq

private def box12112_20_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram219_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram219_left : Option (Grid 12) := box12112_20_gram219_leftRows.map Grid.ofRows
private theorem box12112_20_gram219_left_eq : splitChild? row12112Orientation.signs box12112_20_gram219_run0 0 0 2 3 (31078125070838) false = box12112_20_gram219_left := by decide +kernel

private def box12112_20_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram219_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram219_right : Option (Grid 12) := box12112_20_gram219_rightRows.map Grid.ofRows
private theorem box12112_20_gram219_right_eq : splitChild? row12112Orientation.signs box12112_20_gram219_run0 0 0 2 3 (31078125070838) true = box12112_20_gram219_right := by decide +kernel

private def box12112_20_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram219_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b4324251405154bab263b372b532b432425154bab563b263b372b263b163b372a194b263b372917242109286b276768372838163516350628632653271326132513260322130))).map Grid.toRows)
private def box12112_20_gram220_run0 : Option (Grid 12) := box12112_20_gram220_run0Rows.map Grid.ofRows
private theorem box12112_20_gram220_run0_eq : (box12112_20_gram219_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b4324251405154bab263b372b532b432425154bab563b263b372b263b163b372a194b263b372917242109286b276768372838163516350628632653271326132513260322130)) = box12112_20_gram220_run0 := by decide +kernel

private def box12112_20_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram220_run0.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b43242514051))).map Grid.toRows)
private def box12112_20_gram220_run32 : Option (Grid 12) := box12112_20_gram220_run32Rows.map Grid.ofRows
private theorem box12112_20_gram220_run32_eq : (box12112_20_gram220_run0.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b43242514051)) = box12112_20_gram220_run32 := by decide +kernel

private theorem box12112_20_gram220_run : box12112_20_gram219_left.bind (run row12112Orientation.signs 51 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b4324251405154bab263b372b532b432425154bab563b263b372b263b163b372a194b263b372917242109286b276768372838163516350628632653271326132513260322130) = box12112_20_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b4324251405154bab263b372b532b432425154bab563b263b372b263b163b372a194b263b372917242109286b276768372838163516350628632653271326132513260322130 box12112_20_gram220_run0_eq (box12112_20_gram220_run32_eq)

def box12112_20_gram220 : Tree 12 := .close 51 0x51baa1b8a8b5b1a4a154b532b432b1324231431054bab26343b2b372b832b532b4324251405154bab263b372b532b432425154bab563b263b372b263b163b372a194b263b372917242109286b276768372838163516350628632653271326132513260322130
private theorem box12112_20_gram220_checked : box12112_20_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram220_run (by decide +kernel)

private def box12112_20_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram219_right.bind (run row12112Orientation.signs 25 0x6194648184909062408192719071849181969286918393629062865281528632653281327132613251327032603292712130))).map Grid.toRows)
private def box12112_20_gram221_run0 : Option (Grid 12) := box12112_20_gram221_run0Rows.map Grid.ofRows
private theorem box12112_20_gram221_run0_eq : (box12112_20_gram219_right.bind (run row12112Orientation.signs 25 0x6194648184909062408192719071849181969286918393629062865281528632653281327132613251327032603292712130)) = box12112_20_gram221_run0 := by decide +kernel

private theorem box12112_20_gram221_run : box12112_20_gram219_right.bind (run row12112Orientation.signs 25 0x6194648184909062408192719071849181969286918393629062865281528632653281327132613251327032603292712130) = box12112_20_gram221_run0 :=
  box12112_20_gram221_run0_eq

def box12112_20_gram221 : Tree 12 := .close 25 0x6194648184909062408192719071849181969286918393629062865281528632653281327132613251327032603292712130
private theorem box12112_20_gram221_checked : box12112_20_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram221_run (by decide +kernel)

def box12112_20_gram219 : Tree 12 := .split 3 0x728575327283 2 3 (31078125070838) box12112_20_gram220 box12112_20_gram221
private theorem box12112_20_gram219_checked : box12112_20_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram219_run box12112_20_gram219_left_eq box12112_20_gram219_right_eq box12112_20_gram220_checked box12112_20_gram221_checked

private def box12112_20_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram218_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b37291729286b2767683728353828632))).map Grid.toRows)
private def box12112_20_gram222_run0 : Option (Grid 12) := box12112_20_gram222_run0Rows.map Grid.ofRows
private theorem box12112_20_gram222_run0_eq : (box12112_20_gram218_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b37291729286b2767683728353828632)) = box12112_20_gram222_run0 := by decide +kernel

private theorem box12112_20_gram222_run : box12112_20_gram218_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b163b37291729286b2767683728353828632) = box12112_20_gram222_run0 :=
  box12112_20_gram222_run0_eq

private def box12112_20_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram222_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram222_left : Option (Grid 12) := box12112_20_gram222_leftRows.map Grid.ofRows
private theorem box12112_20_gram222_left_eq : splitChild? row12112Orientation.signs box12112_20_gram222_run0 0 0 2 3 (31078125070838) false = box12112_20_gram222_left := by decide +kernel

private def box12112_20_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram222_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram222_right : Option (Grid 12) := box12112_20_gram222_rightRows.map Grid.ofRows
private theorem box12112_20_gram222_right_eq : splitChild? row12112Orientation.signs box12112_20_gram222_run0 0 0 2 3 (31078125070838) true = box12112_20_gram222_right := by decide +kernel

private def box12112_20_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram222_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b83275326532b13272838163538261322130))).map Grid.toRows)
private def box12112_20_gram223_run0 : Option (Grid 12) := box12112_20_gram223_run0Rows.map Grid.ofRows
private theorem box12112_20_gram223_run0_eq : (box12112_20_gram222_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b83275326532b13272838163538261322130)) = box12112_20_gram223_run0 := by decide +kernel

private theorem box12112_20_gram223_run : box12112_20_gram222_left.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b83275326532b13272838163538261322130) = box12112_20_gram223_run0 :=
  box12112_20_gram223_run0_eq

def box12112_20_gram223 : Tree 12 := .close 19 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b83275326532b13272838163538261322130
private theorem box12112_20_gram223_checked : box12112_20_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram223_run (by decide +kernel)

private def box12112_20_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram222_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram224_run0 : Option (Grid 12) := box12112_20_gram224_run0Rows.map Grid.ofRows
private theorem box12112_20_gram224_run0_eq : (box12112_20_gram222_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_20_gram224_run0 := by decide +kernel

private theorem box12112_20_gram224_run : box12112_20_gram222_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_20_gram224_run0 :=
  box12112_20_gram224_run0_eq

def box12112_20_gram224 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_20_gram224_checked : box12112_20_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram224_run (by decide +kernel)

def box12112_20_gram222 : Tree 12 := .split 13 0xb372b263b372b263b163b37291729286b2767683728353828632 2 3 (31078125070838) box12112_20_gram223 box12112_20_gram224
private theorem box12112_20_gram222_checked : box12112_20_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram222_run box12112_20_gram222_left_eq box12112_20_gram222_right_eq box12112_20_gram223_checked box12112_20_gram224_checked

def box12112_20_gram218 : Tree 12 := .split 2 0x75637632 2 8 (-150397822255977) box12112_20_gram219 box12112_20_gram222
private theorem box12112_20_gram218_checked : box12112_20_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram218_run box12112_20_gram218_left_eq box12112_20_gram218_right_eq box12112_20_gram219_checked box12112_20_gram222_checked

private def box12112_20_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram217_right.bind (run row12112Orientation.signs 3 0x756386526532))).map Grid.toRows)
private def box12112_20_gram225_run0 : Option (Grid 12) := box12112_20_gram225_run0Rows.map Grid.ofRows
private theorem box12112_20_gram225_run0_eq : (box12112_20_gram217_right.bind (run row12112Orientation.signs 3 0x756386526532)) = box12112_20_gram225_run0 := by decide +kernel

private theorem box12112_20_gram225_run : box12112_20_gram217_right.bind (run row12112Orientation.signs 3 0x756386526532) = box12112_20_gram225_run0 :=
  box12112_20_gram225_run0_eq

private def box12112_20_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram225_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram225_left : Option (Grid 12) := box12112_20_gram225_leftRows.map Grid.ofRows
private theorem box12112_20_gram225_left_eq : splitChild? row12112Orientation.signs box12112_20_gram225_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram225_left := by decide +kernel

private def box12112_20_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram225_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram225_right : Option (Grid 12) := box12112_20_gram225_rightRows.map Grid.ofRows
private theorem box12112_20_gram225_right_eq : splitChild? row12112Orientation.signs box12112_20_gram225_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram225_right := by decide +kernel

private def box12112_20_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram225_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082))).map Grid.toRows)
private def box12112_20_gram226_run0 : Option (Grid 12) := box12112_20_gram226_run0Rows.map Grid.ofRows
private theorem box12112_20_gram226_run0_eq : (box12112_20_gram225_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082)) = box12112_20_gram226_run0 := by decide +kernel

private theorem box12112_20_gram226_run : box12112_20_gram225_left.bind (run row12112Orientation.signs 7 0x7285753272857532728572835082) = box12112_20_gram226_run0 :=
  box12112_20_gram226_run0_eq

private def box12112_20_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram226_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram226_left : Option (Grid 12) := box12112_20_gram226_leftRows.map Grid.ofRows
private theorem box12112_20_gram226_left_eq : splitChild? row12112Orientation.signs box12112_20_gram226_run0 0 0 2 3 (31078125070838) false = box12112_20_gram226_left := by decide +kernel

private def box12112_20_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram226_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram226_right : Option (Grid 12) := box12112_20_gram226_rightRows.map Grid.ofRows
private theorem box12112_20_gram226_right_eq : splitChild? row12112Orientation.signs box12112_20_gram226_run0 0 0 2 3 (31078125070838) true = box12112_20_gram226_right := by decide +kernel

private def box12112_20_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram226_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b263b372b263b3724210b2767683728351638632653261322130))).map Grid.toRows)
private def box12112_20_gram227_run0 : Option (Grid 12) := box12112_20_gram227_run0Rows.map Grid.ofRows
private theorem box12112_20_gram227_run0_eq : (box12112_20_gram226_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b263b372b263b3724210b2767683728351638632653261322130)) = box12112_20_gram227_run0 := by decide +kernel

private theorem box12112_20_gram227_run : box12112_20_gram226_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b263b372b263b3724210b2767683728351638632653261322130) = box12112_20_gram227_run0 :=
  box12112_20_gram227_run0_eq

def box12112_20_gram227 : Tree 12 := .close 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b263b372b263b3724210b2767683728351638632653261322130
private theorem box12112_20_gram227_checked : box12112_20_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram227_run (by decide +kernel)

private def box12112_20_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram226_right.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43264814361648043104210b263b3724081b263b372849172859183b26393627532927181969286b37676837283918393628652815286327632653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_20_gram228_run0 : Option (Grid 12) := box12112_20_gram228_run0Rows.map Grid.ofRows
private theorem box12112_20_gram228_run0_eq : (box12112_20_gram226_right.bind (run row12112Orientation.signs 32 0x54bab563b4635463b372b43264814361648043104210b263b3724081b263b372849172859183b26393627532927181969286b37676837283918393628652815286327632653281327132613251328032603292712130)) = box12112_20_gram228_run0 := by decide +kernel

private def box12112_20_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram228_run0.bind (run row12112Orientation.signs 11 0x54bab563b4635463b372b43264814361648043104210))).map Grid.toRows)
private def box12112_20_gram228_run32 : Option (Grid 12) := box12112_20_gram228_run32Rows.map Grid.ofRows
private theorem box12112_20_gram228_run32_eq : (box12112_20_gram228_run0.bind (run row12112Orientation.signs 11 0x54bab563b4635463b372b43264814361648043104210)) = box12112_20_gram228_run32 := by decide +kernel

private theorem box12112_20_gram228_run : box12112_20_gram226_right.bind (run row12112Orientation.signs 43 0x54bab563b4635463b372b43264814361648043104210b263b3724081b263b372849172859183b26393627532927181969286b37676837283918393628652815286327632653281327132613251328032603292712130) = box12112_20_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x54bab563b4635463b372b43264814361648043104210b263b3724081b263b372849172859183b26393627532927181969286b37676837283918393628652815286327632653281327132613251328032603292712130 box12112_20_gram228_run0_eq (box12112_20_gram228_run32_eq)

def box12112_20_gram228 : Tree 12 := .close 43 0x54bab563b4635463b372b43264814361648043104210b263b3724081b263b372849172859183b26393627532927181969286b37676837283918393628652815286327632653281327132613251328032603292712130
private theorem box12112_20_gram228_checked : box12112_20_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram228_run (by decide +kernel)

def box12112_20_gram226 : Tree 12 := .split 7 0x7285753272857532728572835082 2 3 (31078125070838) box12112_20_gram227 box12112_20_gram228
private theorem box12112_20_gram226_checked : box12112_20_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram226_run box12112_20_gram226_left_eq box12112_20_gram226_right_eq box12112_20_gram227_checked box12112_20_gram228_checked

private def box12112_20_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram225_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b563b263b372b832b263b372b263b372b276b16576837283516353828632))).map Grid.toRows)
private def box12112_20_gram229_run0 : Option (Grid 12) := box12112_20_gram229_run0Rows.map Grid.ofRows
private theorem box12112_20_gram229_run0_eq : (box12112_20_gram225_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b563b263b372b832b263b372b263b372b276b16576837283516353828632)) = box12112_20_gram229_run0 := by decide +kernel

private theorem box12112_20_gram229_run : box12112_20_gram225_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b563b263b372b832b263b372b263b372b276b16576837283516353828632) = box12112_20_gram229_run0 :=
  box12112_20_gram229_run0_eq

private def box12112_20_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram229_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram229_left : Option (Grid 12) := box12112_20_gram229_leftRows.map Grid.ofRows
private theorem box12112_20_gram229_left_eq : splitChild? row12112Orientation.signs box12112_20_gram229_run0 0 0 2 3 (31078125070838) false = box12112_20_gram229_left := by decide +kernel

private def box12112_20_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram229_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram229_right : Option (Grid 12) := box12112_20_gram229_rightRows.map Grid.ofRows
private theorem box12112_20_gram229_right_eq : splitChild? row12112Orientation.signs box12112_20_gram229_run0 0 0 2 3 (31078125070838) true = box12112_20_gram229_right := by decide +kernel

private def box12112_20_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram229_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_20_gram230_run0 : Option (Grid 12) := box12112_20_gram230_run0Rows.map Grid.ofRows
private theorem box12112_20_gram230_run0_eq : (box12112_20_gram229_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130)) = box12112_20_gram230_run0 := by decide +kernel

private theorem box12112_20_gram230_run : box12112_20_gram229_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130) = box12112_20_gram230_run0 :=
  box12112_20_gram230_run0_eq

def box12112_20_gram230 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5b873b563816351635382b372a152b83286326532b132613251322130
private theorem box12112_20_gram230_checked : box12112_20_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram230_run (by decide +kernel)

private def box12112_20_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram229_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_20_gram231_run0 : Option (Grid 12) := box12112_20_gram231_run0Rows.map Grid.ofRows
private theorem box12112_20_gram231_run0_eq : (box12112_20_gram229_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_20_gram231_run0 := by decide +kernel

private theorem box12112_20_gram231_run : box12112_20_gram229_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_20_gram231_run0 :=
  box12112_20_gram231_run0_eq

def box12112_20_gram231 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_20_gram231_checked : box12112_20_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram231_run (by decide +kernel)

def box12112_20_gram229 : Tree 12 := .split 18 0xa2b8a8b5b873b563b263b372b832b263b372b263b372b276b16576837283516353828632 2 3 (31078125070838) box12112_20_gram230 box12112_20_gram231
private theorem box12112_20_gram229_checked : box12112_20_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram229_run box12112_20_gram229_left_eq box12112_20_gram229_right_eq box12112_20_gram230_checked box12112_20_gram231_checked

def box12112_20_gram225 : Tree 12 := .split 3 0x756386526532 2 8 (-150397822255977) box12112_20_gram226 box12112_20_gram229
private theorem box12112_20_gram225_checked : box12112_20_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram225_run box12112_20_gram225_left_eq box12112_20_gram225_right_eq box12112_20_gram226_checked box12112_20_gram229_checked

def box12112_20_gram217 : Tree 12 := .split 4 0x7683728386526532 3 6 (-18052787215374) box12112_20_gram218 box12112_20_gram225
private theorem box12112_20_gram217_checked : box12112_20_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram217_run box12112_20_gram217_left_eq box12112_20_gram217_right_eq box12112_20_gram218_checked box12112_20_gram225_checked

private def box12112_20_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram216_right.bind (run row12112Orientation.signs 14 0x92717285753271327285753272857532728575217283726351322130))).map Grid.toRows)
private def box12112_20_gram232_run0 : Option (Grid 12) := box12112_20_gram232_run0Rows.map Grid.ofRows
private theorem box12112_20_gram232_run0_eq : (box12112_20_gram216_right.bind (run row12112Orientation.signs 14 0x92717285753271327285753272857532728575217283726351322130)) = box12112_20_gram232_run0 := by decide +kernel

private theorem box12112_20_gram232_run : box12112_20_gram216_right.bind (run row12112Orientation.signs 14 0x92717285753271327285753272857532728575217283726351322130) = box12112_20_gram232_run0 :=
  box12112_20_gram232_run0_eq

private def box12112_20_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram232_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram232_left : Option (Grid 12) := box12112_20_gram232_leftRows.map Grid.ofRows
private theorem box12112_20_gram232_left_eq : splitChild? row12112Orientation.signs box12112_20_gram232_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram232_left := by decide +kernel

private def box12112_20_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram232_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram232_right : Option (Grid 12) := box12112_20_gram232_rightRows.map Grid.ofRows
private theorem box12112_20_gram232_right_eq : splitChild? row12112Orientation.signs box12112_20_gram232_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram232_right := by decide +kernel

private def box12112_20_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram232_left.bind (run row12112Orientation.signs 9 0xb16586737063506393628632763261326032))).map Grid.toRows)
private def box12112_20_gram233_run0 : Option (Grid 12) := box12112_20_gram233_run0Rows.map Grid.ofRows
private theorem box12112_20_gram233_run0_eq : (box12112_20_gram232_left.bind (run row12112Orientation.signs 9 0xb16586737063506393628632763261326032)) = box12112_20_gram233_run0 := by decide +kernel

private theorem box12112_20_gram233_run : box12112_20_gram232_left.bind (run row12112Orientation.signs 9 0xb16586737063506393628632763261326032) = box12112_20_gram233_run0 :=
  box12112_20_gram233_run0_eq

private def box12112_20_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram233_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram233_left : Option (Grid 12) := box12112_20_gram233_leftRows.map Grid.ofRows
private theorem box12112_20_gram233_left_eq : splitChild? row12112Orientation.signs box12112_20_gram233_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram233_left := by decide +kernel

private def box12112_20_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram233_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram233_right : Option (Grid 12) := box12112_20_gram233_rightRows.map Grid.ofRows
private theorem box12112_20_gram233_right_eq : splitChild? row12112Orientation.signs box12112_20_gram233_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram233_right := by decide +kernel

private def box12112_20_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram233_left.bind (run row12112Orientation.signs 20 0x80969086603290819071976132618031603163216198819691769065768391835082815286328132))).map Grid.toRows)
private def box12112_20_gram234_run0 : Option (Grid 12) := box12112_20_gram234_run0Rows.map Grid.ofRows
private theorem box12112_20_gram234_run0_eq : (box12112_20_gram233_left.bind (run row12112Orientation.signs 20 0x80969086603290819071976132618031603163216198819691769065768391835082815286328132)) = box12112_20_gram234_run0 := by decide +kernel

private theorem box12112_20_gram234_run : box12112_20_gram233_left.bind (run row12112Orientation.signs 20 0x80969086603290819071976132618031603163216198819691769065768391835082815286328132) = box12112_20_gram234_run0 :=
  box12112_20_gram234_run0_eq

def box12112_20_gram234 : Tree 12 := .close 20 0x80969086603290819071976132618031603163216198819691769065768391835082815286328132
private theorem box12112_20_gram234_checked : box12112_20_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram234_run (by decide +kernel)

private def box12112_20_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram233_right.bind (run row12112Orientation.signs 3 0x928672858652))).map Grid.toRows)
private def box12112_20_gram235_run0 : Option (Grid 12) := box12112_20_gram235_run0Rows.map Grid.ofRows
private theorem box12112_20_gram235_run0_eq : (box12112_20_gram233_right.bind (run row12112Orientation.signs 3 0x928672858652)) = box12112_20_gram235_run0 := by decide +kernel

private theorem box12112_20_gram235_run : box12112_20_gram233_right.bind (run row12112Orientation.signs 3 0x928672858652) = box12112_20_gram235_run0 :=
  box12112_20_gram235_run0_eq

private def box12112_20_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram235_run0 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram235_left : Option (Grid 12) := box12112_20_gram235_leftRows.map Grid.ofRows
private theorem box12112_20_gram235_left_eq : splitChild? row12112Orientation.signs box12112_20_gram235_run0 0 0 2 3 (44422937484014) false = box12112_20_gram235_left := by decide +kernel

private def box12112_20_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram235_run0 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram235_right : Option (Grid 12) := box12112_20_gram235_rightRows.map Grid.ofRows
private theorem box12112_20_gram235_right_eq : splitChild? row12112Orientation.signs box12112_20_gram235_run0 0 0 2 3 (44422937484014) true = box12112_20_gram235_right := by decide +kernel

private def box12112_20_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram235_left.bind (run row12112Orientation.signs 32 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b1729362849143914081927186904398819692869086b27691839362805286327632713284919271907181969286728391839362906286528152653281327132613251327032603250322130))).map Grid.toRows)
private def box12112_20_gram236_run0 : Option (Grid 12) := box12112_20_gram236_run0Rows.map Grid.ofRows
private theorem box12112_20_gram236_run0_eq : (box12112_20_gram235_left.bind (run row12112Orientation.signs 32 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b1729362849143914081927186904398819692869086b27691839362805286327632713284919271907181969286728391839362906286528152653281327132613251327032603250322130)) = box12112_20_gram236_run0 := by decide +kernel

private def box12112_20_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram236_run0.bind (run row12112Orientation.signs 26 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b17293628491439140819271))).map Grid.toRows)
private def box12112_20_gram236_run32 : Option (Grid 12) := box12112_20_gram236_run32Rows.map Grid.ofRows
private theorem box12112_20_gram236_run32_eq : (box12112_20_gram236_run0.bind (run row12112Orientation.signs 26 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b17293628491439140819271)) = box12112_20_gram236_run32 := by decide +kernel

private theorem box12112_20_gram236_run : box12112_20_gram235_left.bind (run row12112Orientation.signs 58 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b1729362849143914081927186904398819692869086b27691839362805286327632713284919271907181969286728391839362906286528152653281327132613251327032603250322130) = box12112_20_gram236_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b1729362849143914081927186904398819692869086b27691839362805286327632713284919271907181969286728391839362906286528152653281327132613251327032603250322130 box12112_20_gram236_run0_eq (box12112_20_gram236_run32_eq)

def box12112_20_gram236 : Tree 12 := .close 58 0xb2414231b421b480b8604210439842969286b176b1a5a19476836483b563b263b06365825182b372b1729362849143914081927186904398819692869086b27691839362805286327632713284919271907181969286728391839362906286528152653281327132613251327032603250322130
private theorem box12112_20_gram236_checked : box12112_20_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram236_run (by decide +kernel)

private def box12112_20_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram235_right.bind (run row12112Orientation.signs 11 0x63106198819691839362815286328132613260322130))).map Grid.toRows)
private def box12112_20_gram237_run0 : Option (Grid 12) := box12112_20_gram237_run0Rows.map Grid.ofRows
private theorem box12112_20_gram237_run0_eq : (box12112_20_gram235_right.bind (run row12112Orientation.signs 11 0x63106198819691839362815286328132613260322130)) = box12112_20_gram237_run0 := by decide +kernel

private theorem box12112_20_gram237_run : box12112_20_gram235_right.bind (run row12112Orientation.signs 11 0x63106198819691839362815286328132613260322130) = box12112_20_gram237_run0 :=
  box12112_20_gram237_run0_eq

def box12112_20_gram237 : Tree 12 := .close 11 0x63106198819691839362815286328132613260322130
private theorem box12112_20_gram237_checked : box12112_20_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram237_run (by decide +kernel)

def box12112_20_gram235 : Tree 12 := .split 3 0x928672858652 2 3 (44422937484014) box12112_20_gram236 box12112_20_gram237
private theorem box12112_20_gram235_checked : box12112_20_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram233_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram235_run box12112_20_gram235_left_eq box12112_20_gram235_right_eq box12112_20_gram236_checked box12112_20_gram237_checked

def box12112_20_gram233 : Tree 12 := .split 9 0xb16586737063506393628632763261326032 2 8 (-150397822255977) box12112_20_gram234 box12112_20_gram235
private theorem box12112_20_gram233_checked : box12112_20_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram233_run box12112_20_gram233_left_eq box12112_20_gram233_right_eq box12112_20_gram234_checked box12112_20_gram235_checked

private def box12112_20_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram232_right.bind (run row12112Orientation.signs 9 0x5032b1658673506393627632653261326032))).map Grid.toRows)
private def box12112_20_gram238_run0 : Option (Grid 12) := box12112_20_gram238_run0Rows.map Grid.ofRows
private theorem box12112_20_gram238_run0_eq : (box12112_20_gram232_right.bind (run row12112Orientation.signs 9 0x5032b1658673506393627632653261326032)) = box12112_20_gram238_run0 := by decide +kernel

private theorem box12112_20_gram238_run : box12112_20_gram232_right.bind (run row12112Orientation.signs 9 0x5032b1658673506393627632653261326032) = box12112_20_gram238_run0 :=
  box12112_20_gram238_run0_eq

private def box12112_20_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram238_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram238_left : Option (Grid 12) := box12112_20_gram238_leftRows.map Grid.ofRows
private theorem box12112_20_gram238_left_eq : splitChild? row12112Orientation.signs box12112_20_gram238_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram238_left := by decide +kernel

private def box12112_20_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram238_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram238_right : Option (Grid 12) := box12112_20_gram238_rightRows.map Grid.ofRows
private theorem box12112_20_gram238_right_eq : splitChild? row12112Orientation.signs box12112_20_gram238_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram238_right := by decide +kernel

private def box12112_20_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram238_left.bind (run row12112Orientation.signs 27 0x632121802130329861988196936286919271619881969286728581939183869293628052753271329271928672857283918386328132))).map Grid.toRows)
private def box12112_20_gram239_run0 : Option (Grid 12) := box12112_20_gram239_run0Rows.map Grid.ofRows
private theorem box12112_20_gram239_run0_eq : (box12112_20_gram238_left.bind (run row12112Orientation.signs 27 0x632121802130329861988196936286919271619881969286728581939183869293628052753271329271928672857283918386328132)) = box12112_20_gram239_run0 := by decide +kernel

private theorem box12112_20_gram239_run : box12112_20_gram238_left.bind (run row12112Orientation.signs 27 0x632121802130329861988196936286919271619881969286728581939183869293628052753271329271928672857283918386328132) = box12112_20_gram239_run0 :=
  box12112_20_gram239_run0_eq

def box12112_20_gram239 : Tree 12 := .close 27 0x632121802130329861988196936286919271619881969286728581939183869293628052753271329271928672857283918386328132
private theorem box12112_20_gram239_checked : box12112_20_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram239_run (by decide +kernel)

private theorem box12112_20_gram240_run : box12112_20_gram238_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram238_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram238_right

private def box12112_20_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram238_right 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram240_left : Option (Grid 12) := box12112_20_gram240_leftRows.map Grid.ofRows
private theorem box12112_20_gram240_left_eq : splitChild? row12112Orientation.signs box12112_20_gram238_right 0 0 2 3 (44422937484014) false = box12112_20_gram240_left := by decide +kernel

private def box12112_20_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram238_right 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram240_right : Option (Grid 12) := box12112_20_gram240_rightRows.map Grid.ofRows
private theorem box12112_20_gram240_right_eq : splitChild? row12112Orientation.signs box12112_20_gram238_right 0 0 2 3 (44422937484014) true = box12112_20_gram240_right := by decide +kernel

private def box12112_20_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram240_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a172a251b263b372a172653271325132a251b276a1947683728391835382936286526532813251322130))).map Grid.toRows)
private def box12112_20_gram241_run0 : Option (Grid 12) := box12112_20_gram241_run0Rows.map Grid.ofRows
private theorem box12112_20_gram241_run0_eq : (box12112_20_gram240_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a172a251b263b372a172653271325132a251b276a1947683728391835382936286526532813251322130)) = box12112_20_gram241_run0 := by decide +kernel

private theorem box12112_20_gram241_run : box12112_20_gram240_left.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a172a251b263b372a172653271325132a251b276a1947683728391835382936286526532813251322130) = box12112_20_gram241_run0 :=
  box12112_20_gram241_run0_eq

def box12112_20_gram241 : Tree 12 := .close 26 0x21b7b1a5b563b263b372a172a251b263b372a172653271325132a251b276a1947683728391835382936286526532813251322130
private theorem box12112_20_gram241_checked : box12112_20_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram241_run (by decide +kernel)

private def box12112_20_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram240_right.bind (run row12112Orientation.signs 25 0x8641869084908196908690658692958240819271907181969286728590657283918386528152863281326132703260322130))).map Grid.toRows)
private def box12112_20_gram242_run0 : Option (Grid 12) := box12112_20_gram242_run0Rows.map Grid.ofRows
private theorem box12112_20_gram242_run0_eq : (box12112_20_gram240_right.bind (run row12112Orientation.signs 25 0x8641869084908196908690658692958240819271907181969286728590657283918386528152863281326132703260322130)) = box12112_20_gram242_run0 := by decide +kernel

private theorem box12112_20_gram242_run : box12112_20_gram240_right.bind (run row12112Orientation.signs 25 0x8641869084908196908690658692958240819271907181969286728590657283918386528152863281326132703260322130) = box12112_20_gram242_run0 :=
  box12112_20_gram242_run0_eq

def box12112_20_gram242 : Tree 12 := .close 25 0x8641869084908196908690658692958240819271907181969286728590657283918386528152863281326132703260322130
private theorem box12112_20_gram242_checked : box12112_20_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram242_run (by decide +kernel)

def box12112_20_gram240 : Tree 12 := .split 0 0x0 2 3 (44422937484014) box12112_20_gram241 box12112_20_gram242
private theorem box12112_20_gram240_checked : box12112_20_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram240_run box12112_20_gram240_left_eq box12112_20_gram240_right_eq box12112_20_gram241_checked box12112_20_gram242_checked

def box12112_20_gram238 : Tree 12 := .split 9 0x5032b1658673506393627632653261326032 2 8 (-150397822255977) box12112_20_gram239 box12112_20_gram240
private theorem box12112_20_gram238_checked : box12112_20_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram232_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram238_run box12112_20_gram238_left_eq box12112_20_gram238_right_eq box12112_20_gram239_checked box12112_20_gram240_checked

def box12112_20_gram232 : Tree 12 := .split 14 0x92717285753271327285753272857532728575217283726351322130 3 6 (-18052787215374) box12112_20_gram233 box12112_20_gram238
private theorem box12112_20_gram232_checked : box12112_20_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram232_run box12112_20_gram232_left_eq box12112_20_gram232_right_eq box12112_20_gram233_checked box12112_20_gram238_checked

def box12112_20_gram216 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram217 box12112_20_gram232
private theorem box12112_20_gram216_checked : box12112_20_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram216_run box12112_20_gram216_left_eq box12112_20_gram216_right_eq box12112_20_gram217_checked box12112_20_gram232_checked

private def box12112_20_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram215_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_20_gram243_run0 : Option (Grid 12) := box12112_20_gram243_run0Rows.map Grid.ofRows
private theorem box12112_20_gram243_run0_eq : (box12112_20_gram215_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_20_gram243_run0 := by decide +kernel

private theorem box12112_20_gram243_run : box12112_20_gram215_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_20_gram243_run0 :=
  box12112_20_gram243_run0_eq

private def box12112_20_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram243_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram243_left : Option (Grid 12) := box12112_20_gram243_leftRows.map Grid.ofRows
private theorem box12112_20_gram243_left_eq : splitChild? row12112Orientation.signs box12112_20_gram243_run0 0 0 2 3 (37750531277426) false = box12112_20_gram243_left := by decide +kernel

private def box12112_20_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram243_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram243_right : Option (Grid 12) := box12112_20_gram243_rightRows.map Grid.ofRows
private theorem box12112_20_gram243_right_eq : splitChild? row12112Orientation.signs box12112_20_gram243_run0 0 0 2 3 (37750531277426) true = box12112_20_gram243_right := by decide +kernel

private def box12112_20_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram243_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387a385b873b263b832b387a8b5b873b263b372b832b5325386b263b372b263b372b263b37265328132b276b16576837283816386322130))).map Grid.toRows)
private def box12112_20_gram244_run0 : Option (Grid 12) := box12112_20_gram244_run0Rows.map Grid.ofRows
private theorem box12112_20_gram244_run0_eq : (box12112_20_gram243_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387a385b873b263b832b387a8b5b873b263b372b832b5325386b263b372b263b372b263b37265328132b276b16576837283816386322130)) = box12112_20_gram244_run0 := by decide +kernel

private def box12112_20_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram244_run0.bind (run row12112Orientation.signs 12 0xb387b873b263b832b387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_20_gram244_run32 : Option (Grid 12) := box12112_20_gram244_run32Rows.map Grid.ofRows
private theorem box12112_20_gram244_run32_eq : (box12112_20_gram244_run0.bind (run row12112Orientation.signs 12 0xb387b873b263b832b387b873b263b832b387b873b263b832)) = box12112_20_gram244_run32 := by decide +kernel

private theorem box12112_20_gram244_run : box12112_20_gram243_left.bind (run row12112Orientation.signs 44 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387a385b873b263b832b387a8b5b873b263b372b832b5325386b263b372b263b372b263b37265328132b276b16576837283816386322130) = box12112_20_gram244_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387a385b873b263b832b387a8b5b873b263b372b832b5325386b263b372b263b372b263b37265328132b276b16576837283816386322130 box12112_20_gram244_run0_eq (box12112_20_gram244_run32_eq)

private def box12112_20_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram244_run32 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram244_left : Option (Grid 12) := box12112_20_gram244_leftRows.map Grid.ofRows
private theorem box12112_20_gram244_left_eq : splitChild? row12112Orientation.signs box12112_20_gram244_run32 0 0 3 6 (-18052787215374) false = box12112_20_gram244_left := by decide +kernel

private def box12112_20_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram244_run32 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram244_right : Option (Grid 12) := box12112_20_gram244_rightRows.map Grid.ofRows
private theorem box12112_20_gram244_right_eq : splitChild? row12112Orientation.signs box12112_20_gram244_run32 0 0 3 6 (-18052787215374) true = box12112_20_gram244_right := by decide +kernel

private def box12112_20_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram244_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386a8b5a265a6b3b8738673b2637263b372b832b53265325386a3b576b3b563b2637263b3726532538676b38673b26372636532b387538686b376b3b873b8326132))).map Grid.toRows)
private def box12112_20_gram245_run0 : Option (Grid 12) := box12112_20_gram245_run0Rows.map Grid.ofRows
private theorem box12112_20_gram245_run0_eq : (box12112_20_gram244_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386a8b5a265a6b3b8738673b2637263b372b832b53265325386a3b576b3b563b2637263b3726532538676b38673b26372636532b387538686b376b3b873b8326132)) = box12112_20_gram245_run0 := by decide +kernel

private def box12112_20_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram245_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386))).map Grid.toRows)
private def box12112_20_gram245_run32 : Option (Grid 12) := box12112_20_gram245_run32Rows.map Grid.ofRows
private theorem box12112_20_gram245_run32_eq : (box12112_20_gram245_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386)) = box12112_20_gram245_run32 := by decide +kernel

private theorem box12112_20_gram245_run : box12112_20_gram244_left.bind (run row12112Orientation.signs 49 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386a8b5a265a6b3b8738673b2637263b372b832b53265325386a3b576b3b563b2637263b3726532538676b38673b26372636532b387538686b376b3b873b8326132) = box12112_20_gram245_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386a8b5a265a6b3b8738673b2637263b372b832b53265325386a3b576b3b563b2637263b3726532538676b38673b26372636532b387538686b376b3b873b8326132 box12112_20_gram245_run0_eq (box12112_20_gram245_run32_eq)

def box12112_20_gram245 : Tree 12 := .close 49 0x51baa1b8a187a8b5b1a5b87381635163a182b372b832b532b1325132a7b8a2b85386a8b5a265a6b3b8738673b2637263b372b832b53265325386a3b576b3b563b2637263b3726532538676b38673b26372636532b387538686b376b3b873b8326132
private theorem box12112_20_gram245_checked : box12112_20_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram245_run (by decide +kernel)

private def box12112_20_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram244_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b563a152b83275326532b1325132a2b85386a8b5b26351638632b53265326132))).map Grid.toRows)
private def box12112_20_gram246_run0 : Option (Grid 12) := box12112_20_gram246_run0Rows.map Grid.ofRows
private theorem box12112_20_gram246_run0_eq : (box12112_20_gram244_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b563a152b83275326532b1325132a2b85386a8b5b26351638632b53265326132)) = box12112_20_gram246_run0 := by decide +kernel

private theorem box12112_20_gram246_run : box12112_20_gram244_right.bind (run row12112Orientation.signs 23 0x51baa1b8a187a8b5a7b5b1a5b873b563a152b83275326532b1325132a2b85386a8b5b26351638632b53265326132) = box12112_20_gram246_run0 :=
  box12112_20_gram246_run0_eq

def box12112_20_gram246 : Tree 12 := .close 23 0x51baa1b8a187a8b5a7b5b1a5b873b563a152b83275326532b1325132a2b85386a8b5b26351638632b53265326132
private theorem box12112_20_gram246_checked : box12112_20_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram246_run (by decide +kernel)

def box12112_20_gram244 : Tree 12 := .split 44 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387a385b873b263b832b387a8b5b873b263b372b832b5325386b263b372b263b372b263b37265328132b276b16576837283816386322130 3 6 (-18052787215374) box12112_20_gram245 box12112_20_gram246
private theorem box12112_20_gram244_checked : box12112_20_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram244_run box12112_20_gram244_left_eq box12112_20_gram244_right_eq box12112_20_gram245_checked box12112_20_gram246_checked

private def box12112_20_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram243_right.bind (run row12112Orientation.signs 4 0x7132728372632130))).map Grid.toRows)
private def box12112_20_gram247_run0 : Option (Grid 12) := box12112_20_gram247_run0Rows.map Grid.ofRows
private theorem box12112_20_gram247_run0_eq : (box12112_20_gram243_right.bind (run row12112Orientation.signs 4 0x7132728372632130)) = box12112_20_gram247_run0 := by decide +kernel

private theorem box12112_20_gram247_run : box12112_20_gram243_right.bind (run row12112Orientation.signs 4 0x7132728372632130) = box12112_20_gram247_run0 :=
  box12112_20_gram247_run0_eq

private def box12112_20_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram247_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram247_left : Option (Grid 12) := box12112_20_gram247_leftRows.map Grid.ofRows
private theorem box12112_20_gram247_left_eq : splitChild? row12112Orientation.signs box12112_20_gram247_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram247_left := by decide +kernel

private def box12112_20_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram247_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram247_right : Option (Grid 12) := box12112_20_gram247_rightRows.map Grid.ofRows
private theorem box12112_20_gram247_right_eq : splitChild? row12112Orientation.signs box12112_20_gram247_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram247_right := by decide +kernel

private def box12112_20_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram247_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37293629271b276b165768386326032))).map Grid.toRows)
private def box12112_20_gram248_run0 : Option (Grid 12) := box12112_20_gram248_run0Rows.map Grid.ofRows
private theorem box12112_20_gram248_run0_eq : (box12112_20_gram247_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37293629271b276b165768386326032)) = box12112_20_gram248_run0 := by decide +kernel

private theorem box12112_20_gram248_run : box12112_20_gram247_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37293629271b276b165768386326032) = box12112_20_gram248_run0 :=
  box12112_20_gram248_run0_eq

private def box12112_20_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram248_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram248_left : Option (Grid 12) := box12112_20_gram248_leftRows.map Grid.ofRows
private theorem box12112_20_gram248_left_eq : splitChild? row12112Orientation.signs box12112_20_gram248_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram248_left := by decide +kernel

private def box12112_20_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram248_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram248_right : Option (Grid 12) := box12112_20_gram248_rightRows.map Grid.ofRows
private theorem box12112_20_gram248_right_eq : splitChild? row12112Orientation.signs box12112_20_gram248_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram248_right := by decide +kernel

private def box12112_20_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram248_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a251a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362a052b8326532b13271325132b03250329271928672839183b2638063506353825082b37286328132))).map Grid.toRows)
private def box12112_20_gram249_run0 : Option (Grid 12) := box12112_20_gram249_run0Rows.map Grid.ofRows
private theorem box12112_20_gram249_run0_eq : (box12112_20_gram248_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a251a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362a052b8326532b13271325132b03250329271928672839183b2638063506353825082b37286328132)) = box12112_20_gram249_run0 := by decide +kernel

private def box12112_20_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram249_run0.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b3729362a152b132a2b19271a251a150))).map Grid.toRows)
private def box12112_20_gram249_run32 : Option (Grid 12) := box12112_20_gram249_run32Rows.map Grid.ofRows
private theorem box12112_20_gram249_run32_eq : (box12112_20_gram249_run0.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b3729362a152b132a2b19271a251a150)) = box12112_20_gram249_run32 := by decide +kernel

private theorem box12112_20_gram249_run : box12112_20_gram248_left.bind (run row12112Orientation.signs 44 0xb1a5a1949183b563b3729362a152b132a2b19271a251a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362a052b8326532b13271325132b03250329271928672839183b2638063506353825082b37286328132) = box12112_20_gram249_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5a1949183b563b3729362a152b132a2b19271a251a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362a052b8326532b13271325132b03250329271928672839183b2638063506353825082b37286328132 box12112_20_gram249_run0_eq (box12112_20_gram249_run32_eq)

def box12112_20_gram249 : Tree 12 := .close 44 0xb1a5a1949183b563b3729362a152b132a2b19271a251a15051baa0b8a8b5b1a5a1949183b873b563b263b063b3729362a052b8326532b13271325132b03250329271928672839183b2638063506353825082b37286328132
private theorem box12112_20_gram249_checked : box12112_20_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram249_run (by decide +kernel)

private def box12112_20_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram248_right.bind (run row12112Orientation.signs 18 0x51bab1a5b132a150a0b8a8b5b873b563b063b372a052b832653251325032728350635382))).map Grid.toRows)
private def box12112_20_gram250_run0 : Option (Grid 12) := box12112_20_gram250_run0Rows.map Grid.ofRows
private theorem box12112_20_gram250_run0_eq : (box12112_20_gram248_right.bind (run row12112Orientation.signs 18 0x51bab1a5b132a150a0b8a8b5b873b563b063b372a052b832653251325032728350635382)) = box12112_20_gram250_run0 := by decide +kernel

private theorem box12112_20_gram250_run : box12112_20_gram248_right.bind (run row12112Orientation.signs 18 0x51bab1a5b132a150a0b8a8b5b873b563b063b372a052b832653251325032728350635382) = box12112_20_gram250_run0 :=
  box12112_20_gram250_run0_eq

def box12112_20_gram250 : Tree 12 := .close 18 0x51bab1a5b132a150a0b8a8b5b873b563b063b372a052b832653251325032728350635382
private theorem box12112_20_gram250_checked : box12112_20_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram248_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram250_run (by decide +kernel)

def box12112_20_gram248 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b37293629271b276b165768386326032 2 8 (-127490167093845) box12112_20_gram249 box12112_20_gram250
private theorem box12112_20_gram248_checked : box12112_20_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram248_run box12112_20_gram248_left_eq box12112_20_gram248_right_eq box12112_20_gram249_checked box12112_20_gram250_checked

private def box12112_20_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram247_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372a0525032b276b1657683816350637632653261326032))).map Grid.toRows)
private def box12112_20_gram251_run0 : Option (Grid 12) := box12112_20_gram251_run0Rows.map Grid.ofRows
private theorem box12112_20_gram251_run0_eq : (box12112_20_gram247_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372a0525032b276b1657683816350637632653261326032)) = box12112_20_gram251_run0 := by decide +kernel

private theorem box12112_20_gram251_run : box12112_20_gram247_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372a0525032b276b1657683816350637632653261326032) = box12112_20_gram251_run0 :=
  box12112_20_gram251_run0_eq

private def box12112_20_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram251_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram251_left : Option (Grid 12) := box12112_20_gram251_leftRows.map Grid.ofRows
private theorem box12112_20_gram251_left_eq : splitChild? row12112Orientation.signs box12112_20_gram251_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram251_left := by decide +kernel

private def box12112_20_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram251_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram251_right : Option (Grid 12) := box12112_20_gram251_rightRows.map Grid.ofRows
private theorem box12112_20_gram251_right_eq : splitChild? row12112Orientation.signs box12112_20_gram251_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram251_right := by decide +kernel

private def box12112_20_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram251_left.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873b563b263b372b832b132b032a150a0b8a8b5a1949183b873b563b263b063b372936265325132b0325032927192867283b263806353825082b372b83286328132))).map Grid.toRows)
private def box12112_20_gram252_run0 : Option (Grid 12) := box12112_20_gram252_run0Rows.map Grid.ofRows
private theorem box12112_20_gram252_run0_eq : (box12112_20_gram251_left.bind (run row12112Orientation.signs 32 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873b563b263b372b832b132b032a150a0b8a8b5a1949183b873b563b263b063b372936265325132b0325032927192867283b263806353825082b372b83286328132)) = box12112_20_gram252_run0 := by decide +kernel

private def box12112_20_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram252_run0.bind (run row12112Orientation.signs 14 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873))).map Grid.toRows)
private def box12112_20_gram252_run32 : Option (Grid 12) := box12112_20_gram252_run32Rows.map Grid.ofRows
private theorem box12112_20_gram252_run32_eq : (box12112_20_gram252_run0.bind (run row12112Orientation.signs 14 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873)) = box12112_20_gram252_run32 := by decide +kernel

private theorem box12112_20_gram252_run : box12112_20_gram251_left.bind (run row12112Orientation.signs 46 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873b563b263b372b832b132b032a150a0b8a8b5a1949183b873b563b263b063b372936265325132b0325032927192867283b263806353825082b372b83286328132) = box12112_20_gram252_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873b563b263b372b832b132b032a150a0b8a8b5a1949183b873b563b263b063b372936265325132b0325032927192867283b263806353825082b372b83286328132 box12112_20_gram252_run0_eq (box12112_20_gram252_run32_eq)

def box12112_20_gram252 : Tree 12 := .close 46 0x325151bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a285b873b563b263b372b832b132b032a150a0b8a8b5a1949183b873b563b263b063b372936265325132b0325032927192867283b263806353825082b372b83286328132
private theorem box12112_20_gram252_checked : box12112_20_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram252_run (by decide +kernel)

private def box12112_20_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram251_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b372b83286328132))).map Grid.toRows)
private def box12112_20_gram253_run0 : Option (Grid 12) := box12112_20_gram253_run0Rows.map Grid.ofRows
private theorem box12112_20_gram253_run0_eq : (box12112_20_gram251_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b372b83286328132)) = box12112_20_gram253_run0 := by decide +kernel

private theorem box12112_20_gram253_run : box12112_20_gram251_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b372b83286328132) = box12112_20_gram253_run0 :=
  box12112_20_gram253_run0_eq

def box12112_20_gram253 : Tree 12 := .close 20 0x21b7b1a5b563b263a182b372653271325132a8b5a2857283b873b56365825382b372b83286328132
private theorem box12112_20_gram253_checked : box12112_20_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram253_run (by decide +kernel)

def box12112_20_gram251 : Tree 12 := .split 15 0xb263b372b263b372a0525032b276b1657683816350637632653261326032 2 8 (-127490167093845) box12112_20_gram252 box12112_20_gram253
private theorem box12112_20_gram251_checked : box12112_20_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram251_run box12112_20_gram251_left_eq box12112_20_gram251_right_eq box12112_20_gram252_checked box12112_20_gram253_checked

def box12112_20_gram247 : Tree 12 := .split 4 0x7132728372632130 3 6 (-18052787215374) box12112_20_gram248 box12112_20_gram251
private theorem box12112_20_gram247_checked : box12112_20_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram247_run box12112_20_gram247_left_eq box12112_20_gram247_right_eq box12112_20_gram248_checked box12112_20_gram251_checked

def box12112_20_gram243 : Tree 12 := .split 1 0x8652 2 3 (37750531277426) box12112_20_gram244 box12112_20_gram247
private theorem box12112_20_gram243_checked : box12112_20_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram243_run box12112_20_gram243_left_eq box12112_20_gram243_right_eq box12112_20_gram244_checked box12112_20_gram247_checked

def box12112_20_gram215 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-138943994674911) box12112_20_gram216 box12112_20_gram243
theorem box12112_20_gram215_checked : box12112_20_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram215_run box12112_20_gram215_left_eq box12112_20_gram215_right_eq box12112_20_gram216_checked box12112_20_gram243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
