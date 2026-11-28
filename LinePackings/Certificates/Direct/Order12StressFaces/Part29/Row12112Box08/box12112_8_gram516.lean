module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_8_gram516_run : box12112_8_gram322_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram322_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram322_right

private def box12112_8_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram322_right 0 0 2 8 (-111677642323811) false).map Grid.toRows)
private def box12112_8_gram516_left : Option (Grid 12) := box12112_8_gram516_leftRows.map Grid.ofRows
private theorem box12112_8_gram516_left_eq : splitChild? row12112Orientation.signs box12112_8_gram322_right 0 0 2 8 (-111677642323811) false = box12112_8_gram516_left := by decide +kernel

private def box12112_8_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram322_right 0 0 2 8 (-111677642323811) true).map Grid.toRows)
private def box12112_8_gram516_right : Option (Grid 12) := box12112_8_gram516_rightRows.map Grid.ofRows
private theorem box12112_8_gram516_right_eq : splitChild? row12112Orientation.signs box12112_8_gram322_right 0 0 2 8 (-111677642323811) true = box12112_8_gram516_right := by decide +kernel

private def box12112_8_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram516_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12112_8_gram517_run0 : Option (Grid 12) := box12112_8_gram517_run0Rows.map Grid.ofRows
private theorem box12112_8_gram517_run0_eq : (box12112_8_gram516_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_8_gram517_run0 := by decide +kernel

private theorem box12112_8_gram517_run : box12112_8_gram516_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_8_gram517_run0 :=
  box12112_8_gram517_run0_eq

private def box12112_8_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram517_run0 0 0 2 3 (77554305579231) false).map Grid.toRows)
private def box12112_8_gram517_left : Option (Grid 12) := box12112_8_gram517_leftRows.map Grid.ofRows
private theorem box12112_8_gram517_left_eq : splitChild? row12112Orientation.signs box12112_8_gram517_run0 0 0 2 3 (77554305579231) false = box12112_8_gram517_left := by decide +kernel

private def box12112_8_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram517_run0 0 0 2 3 (77554305579231) true).map Grid.toRows)
private def box12112_8_gram517_right : Option (Grid 12) := box12112_8_gram517_rightRows.map Grid.ofRows
private theorem box12112_8_gram517_right_eq : splitChild? row12112Orientation.signs box12112_8_gram517_run0 0 0 2 3 (77554305579231) true = box12112_8_gram517_right := by decide +kernel

private theorem box12112_8_gram518_run : box12112_8_gram517_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram517_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram517_left

private def box12112_8_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram517_left 0 0 3 6 (157253478608355) false).map Grid.toRows)
private def box12112_8_gram518_left : Option (Grid 12) := box12112_8_gram518_leftRows.map Grid.ofRows
private theorem box12112_8_gram518_left_eq : splitChild? row12112Orientation.signs box12112_8_gram517_left 0 0 3 6 (157253478608355) false = box12112_8_gram518_left := by decide +kernel

private def box12112_8_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram517_left 0 0 3 6 (157253478608355) true).map Grid.toRows)
private def box12112_8_gram518_right : Option (Grid 12) := box12112_8_gram518_rightRows.map Grid.ofRows
private theorem box12112_8_gram518_right_eq : splitChild? row12112Orientation.signs box12112_8_gram517_left 0 0 3 6 (157253478608355) true = box12112_8_gram518_right := by decide +kernel

private def box12112_8_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram518_left.bind (run row12112Orientation.signs 31 0xb38732b6b8738673b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130))).map Grid.toRows)
private def box12112_8_gram519_run0 : Option (Grid 12) := box12112_8_gram519_run0Rows.map Grid.ofRows
private theorem box12112_8_gram519_run0_eq : (box12112_8_gram518_left.bind (run row12112Orientation.signs 31 0xb38732b6b8738673b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130)) = box12112_8_gram519_run0 := by decide +kernel

private theorem box12112_8_gram519_run : box12112_8_gram518_left.bind (run row12112Orientation.signs 31 0xb38732b6b8738673b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130) = box12112_8_gram519_run0 :=
  box12112_8_gram519_run0_eq

private def box12112_8_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram519_run0 0 0 2 8 (-155441931683824) false).map Grid.toRows)
private def box12112_8_gram519_left : Option (Grid 12) := box12112_8_gram519_leftRows.map Grid.ofRows
private theorem box12112_8_gram519_left_eq : splitChild? row12112Orientation.signs box12112_8_gram519_run0 0 0 2 8 (-155441931683824) false = box12112_8_gram519_left := by decide +kernel

private def box12112_8_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram519_run0 0 0 2 8 (-155441931683824) true).map Grid.toRows)
private def box12112_8_gram519_right : Option (Grid 12) := box12112_8_gram519_rightRows.map Grid.ofRows
private theorem box12112_8_gram519_right_eq : splitChild? row12112Orientation.signs box12112_8_gram519_run0 0 0 2 8 (-155441931683824) true = box12112_8_gram519_right := by decide +kernel

private def box12112_8_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram519_left.bind (run row12112Orientation.signs 31 0x32b6b387b873b36281322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_8_gram520_run0 : Option (Grid 12) := box12112_8_gram520_run0Rows.map Grid.ofRows
private theorem box12112_8_gram520_run0_eq : (box12112_8_gram519_left.bind (run row12112Orientation.signs 31 0x32b6b387b873b36281322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_8_gram520_run0 := by decide +kernel

private theorem box12112_8_gram520_run : box12112_8_gram519_left.bind (run row12112Orientation.signs 31 0x32b6b387b873b36281322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_8_gram520_run0 :=
  box12112_8_gram520_run0_eq

private def box12112_8_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram520_run0 0 0 3 6 (133155045552677) false).map Grid.toRows)
private def box12112_8_gram520_left : Option (Grid 12) := box12112_8_gram520_leftRows.map Grid.ofRows
private theorem box12112_8_gram520_left_eq : splitChild? row12112Orientation.signs box12112_8_gram520_run0 0 0 3 6 (133155045552677) false = box12112_8_gram520_left := by decide +kernel

private def box12112_8_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram520_run0 0 0 3 6 (133155045552677) true).map Grid.toRows)
private def box12112_8_gram520_right : Option (Grid 12) := box12112_8_gram520_rightRows.map Grid.ofRows
private theorem box12112_8_gram520_right_eq : splitChild? row12112Orientation.signs box12112_8_gram520_run0 0 0 3 6 (133155045552677) true = box12112_8_gram520_right := by decide +kernel

private def box12112_8_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram520_left.bind (run row12112Orientation.signs 17 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b387b873b362b263))).map Grid.toRows)
private def box12112_8_gram521_run0 : Option (Grid 12) := box12112_8_gram521_run0Rows.map Grid.ofRows
private theorem box12112_8_gram521_run0_eq : (box12112_8_gram520_left.bind (run row12112Orientation.signs 17 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b387b873b362b263)) = box12112_8_gram521_run0 := by decide +kernel

private theorem box12112_8_gram521_run : box12112_8_gram520_left.bind (run row12112Orientation.signs 17 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b387b873b362b263) = box12112_8_gram521_run0 :=
  box12112_8_gram521_run0_eq

def box12112_8_gram521 : Tree 12 := .close 17 0x803232b6b387b873b362b38732b6b873b263b362b38732b6b873b387b873b362b263
private theorem box12112_8_gram521_checked : box12112_8_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram520_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram521_run (by decide +kernel)

private def box12112_8_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram520_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130))).map Grid.toRows)
private def box12112_8_gram522_run0 : Option (Grid 12) := box12112_8_gram522_run0Rows.map Grid.ofRows
private theorem box12112_8_gram522_run0_eq : (box12112_8_gram520_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130)) = box12112_8_gram522_run0 := by decide +kernel

private theorem box12112_8_gram522_run : box12112_8_gram520_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130) = box12112_8_gram522_run0 :=
  box12112_8_gram522_run0_eq

def box12112_8_gram522 : Tree 12 := .close 6 0x8231213032b6813282312130
private theorem box12112_8_gram522_checked : box12112_8_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram520_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram522_run (by decide +kernel)

def box12112_8_gram520 : Tree 12 := .split 31 0x32b6b387b873b36281322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 3 6 (133155045552677) box12112_8_gram521 box12112_8_gram522
private theorem box12112_8_gram520_checked : box12112_8_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram519_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram520_run box12112_8_gram520_left_eq box12112_8_gram520_right_eq box12112_8_gram521_checked box12112_8_gram522_checked

private def box12112_8_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram519_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_8_gram523_run0 : Option (Grid 12) := box12112_8_gram523_run0Rows.map Grid.ofRows
private theorem box12112_8_gram523_run0_eq : (box12112_8_gram519_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_8_gram523_run0 := by decide +kernel

private def box12112_8_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram523_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_8_gram523_run32 : Option (Grid 12) := box12112_8_gram523_run32Rows.map Grid.ofRows
private theorem box12112_8_gram523_run32_eq : (box12112_8_gram523_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_8_gram523_run32 := by decide +kernel

private theorem box12112_8_gram523_run : box12112_8_gram519_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_8_gram523_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_8_gram523_run0_eq (box12112_8_gram523_run32_eq)

private def box12112_8_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram523_run32 0 0 3 6 (133155045552677) false).map Grid.toRows)
private def box12112_8_gram523_left : Option (Grid 12) := box12112_8_gram523_leftRows.map Grid.ofRows
private theorem box12112_8_gram523_left_eq : splitChild? row12112Orientation.signs box12112_8_gram523_run32 0 0 3 6 (133155045552677) false = box12112_8_gram523_left := by decide +kernel

private def box12112_8_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram523_run32 0 0 3 6 (133155045552677) true).map Grid.toRows)
private def box12112_8_gram523_right : Option (Grid 12) := box12112_8_gram523_rightRows.map Grid.ofRows
private theorem box12112_8_gram523_right_eq : splitChild? row12112Orientation.signs box12112_8_gram523_run32 0 0 3 6 (133155045552677) true = box12112_8_gram523_right := by decide +kernel

private def box12112_8_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram523_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b6a8b5728575b372b3b583b873b5637563b263b372b36232b6728576b372b37563b2637263b36265325120b38732b67683b873b2635063b36265326032))).map Grid.toRows)
private def box12112_8_gram524_run0 : Option (Grid 12) := box12112_8_gram524_run0Rows.map Grid.ofRows
private theorem box12112_8_gram524_run0_eq : (box12112_8_gram523_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b6a8b5728575b372b3b583b873b5637563b263b372b36232b6728576b372b37563b2637263b36265325120b38732b67683b873b2635063b36265326032)) = box12112_8_gram524_run0 := by decide +kernel

private def box12112_8_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram524_run0.bind (run row12112Orientation.signs 16 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8))).map Grid.toRows)
private def box12112_8_gram524_run32 : Option (Grid 12) := box12112_8_gram524_run32Rows.map Grid.ofRows
private theorem box12112_8_gram524_run32_eq : (box12112_8_gram524_run0.bind (run row12112Orientation.signs 16 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8)) = box12112_8_gram524_run32 := by decide +kernel

private theorem box12112_8_gram524_run : box12112_8_gram523_left.bind (run row12112Orientation.signs 48 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b6a8b5728575b372b3b583b873b5637563b263b372b36232b6728576b372b37563b2637263b36265325120b38732b67683b873b2635063b36265326032) = box12112_8_gram524_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b6a8b5728575b372b3b583b873b5637563b263b372b36232b6728576b372b37563b2637263b36265325120b38732b67683b873b2635063b36265326032 box12112_8_gram524_run0_eq (box12112_8_gram524_run32_eq)

def box12112_8_gram524 : Tree 12 := .close 48 0x51bab1a5a194b583b873b563b372b1729172b362a152653271325132213053b8a2b832b6a8b5728575b372b3b583b873b5637563b263b372b36232b6728576b372b37563b2637263b36265325120b38732b67683b873b2635063b36265326032
private theorem box12112_8_gram524_checked : box12112_8_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram523_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram524_run (by decide +kernel)

private def box12112_8_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram523_right.bind (run row12112Orientation.signs 27 0x21b5b1a5a194b583b183b873b563b263b36291628162653261325132927121305120b38732b6b2867285b87350638653b36265326032))).map Grid.toRows)
private def box12112_8_gram525_run0 : Option (Grid 12) := box12112_8_gram525_run0Rows.map Grid.ofRows
private theorem box12112_8_gram525_run0_eq : (box12112_8_gram523_right.bind (run row12112Orientation.signs 27 0x21b5b1a5a194b583b183b873b563b263b36291628162653261325132927121305120b38732b6b2867285b87350638653b36265326032)) = box12112_8_gram525_run0 := by decide +kernel

private theorem box12112_8_gram525_run : box12112_8_gram523_right.bind (run row12112Orientation.signs 27 0x21b5b1a5a194b583b183b873b563b263b36291628162653261325132927121305120b38732b6b2867285b87350638653b36265326032) = box12112_8_gram525_run0 :=
  box12112_8_gram525_run0_eq

def box12112_8_gram525 : Tree 12 := .close 27 0x21b5b1a5a194b583b183b873b563b263b36291628162653261325132927121305120b38732b6b2867285b87350638653b36265326032
private theorem box12112_8_gram525_checked : box12112_8_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram523_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram525_run (by decide +kernel)

def box12112_8_gram523 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (133155045552677) box12112_8_gram524 box12112_8_gram525
private theorem box12112_8_gram523_checked : box12112_8_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram519_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram523_run box12112_8_gram523_left_eq box12112_8_gram523_right_eq box12112_8_gram524_checked box12112_8_gram525_checked

def box12112_8_gram519 : Tree 12 := .split 31 0xb38732b6b8738673b263b362b38732b6b873b263b362b387b873b263b36232b6b387b873b173b263b362b387b873b263b362b387b873b263b362b2636130 2 8 (-155441931683824) box12112_8_gram520 box12112_8_gram523
private theorem box12112_8_gram519_checked : box12112_8_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram518_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram519_run box12112_8_gram519_left_eq box12112_8_gram519_right_eq box12112_8_gram520_checked box12112_8_gram523_checked

private def box12112_8_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram518_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_8_gram526_run0 : Option (Grid 12) := box12112_8_gram526_run0Rows.map Grid.ofRows
private theorem box12112_8_gram526_run0_eq : (box12112_8_gram518_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_8_gram526_run0 := by decide +kernel

private theorem box12112_8_gram526_run : box12112_8_gram518_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_8_gram526_run0 :=
  box12112_8_gram526_run0_eq

def box12112_8_gram526 : Tree 12 := .close 3 0x806386526583
private theorem box12112_8_gram526_checked : box12112_8_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram526_run (by decide +kernel)

def box12112_8_gram518 : Tree 12 := .split 0 0x0 3 6 (157253478608355) box12112_8_gram519 box12112_8_gram526
private theorem box12112_8_gram518_checked : box12112_8_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram518_run box12112_8_gram518_left_eq box12112_8_gram518_right_eq box12112_8_gram519_checked box12112_8_gram526_checked

private def box12112_8_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram517_right.bind (run row12112Orientation.signs 22 0x213032106582b062813260329271213032108673823176212130612032107283813261322130321072302130))).map Grid.toRows)
private def box12112_8_gram527_run0 : Option (Grid 12) := box12112_8_gram527_run0Rows.map Grid.ofRows
private theorem box12112_8_gram527_run0_eq : (box12112_8_gram517_right.bind (run row12112Orientation.signs 22 0x213032106582b062813260329271213032108673823176212130612032107283813261322130321072302130)) = box12112_8_gram527_run0 := by decide +kernel

private theorem box12112_8_gram527_run : box12112_8_gram517_right.bind (run row12112Orientation.signs 22 0x213032106582b062813260329271213032108673823176212130612032107283813261322130321072302130) = box12112_8_gram527_run0 :=
  box12112_8_gram527_run0_eq

private def box12112_8_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram527_run0 0 0 3 6 (157253478608355) false).map Grid.toRows)
private def box12112_8_gram527_left : Option (Grid 12) := box12112_8_gram527_leftRows.map Grid.ofRows
private theorem box12112_8_gram527_left_eq : splitChild? row12112Orientation.signs box12112_8_gram527_run0 0 0 3 6 (157253478608355) false = box12112_8_gram527_left := by decide +kernel

private def box12112_8_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram527_run0 0 0 3 6 (157253478608355) true).map Grid.toRows)
private def box12112_8_gram527_right : Option (Grid 12) := box12112_8_gram527_rightRows.map Grid.ofRows
private theorem box12112_8_gram527_right_eq : splitChild? row12112Orientation.signs box12112_8_gram527_run0 0 0 3 6 (157253478608355) true = box12112_8_gram527_right := by decide +kernel

private def box12112_8_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram527_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b387b8734391b3629362513292715186b173b26386539162516265326132))).map Grid.toRows)
private def box12112_8_gram528_run0 : Option (Grid 12) := box12112_8_gram528_run0Rows.map Grid.ofRows
private theorem box12112_8_gram528_run0_eq : (box12112_8_gram527_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b387b8734391b3629362513292715186b173b26386539162516265326132)) = box12112_8_gram528_run0 := by decide +kernel

private def box12112_8_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram528_run0.bind (run row12112Orientation.signs 3 0xb387b873b263))).map Grid.toRows)
private def box12112_8_gram528_run32 : Option (Grid 12) := box12112_8_gram528_run32Rows.map Grid.ofRows
private theorem box12112_8_gram528_run32_eq : (box12112_8_gram528_run0.bind (run row12112Orientation.signs 3 0xb387b873b263)) = box12112_8_gram528_run32 := by decide +kernel

private theorem box12112_8_gram528_run : box12112_8_gram527_left.bind (run row12112Orientation.signs 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b387b8734391b3629362513292715186b173b26386539162516265326132) = box12112_8_gram528_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b387b8734391b3629362513292715186b173b26386539162516265326132 box12112_8_gram528_run0_eq (box12112_8_gram528_run32_eq)

private def box12112_8_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram528_run32 0 0 3 6 (133155045552677) false).map Grid.toRows)
private def box12112_8_gram528_left : Option (Grid 12) := box12112_8_gram528_leftRows.map Grid.ofRows
private theorem box12112_8_gram528_left_eq : splitChild? row12112Orientation.signs box12112_8_gram528_run32 0 0 3 6 (133155045552677) false = box12112_8_gram528_left := by decide +kernel

private def box12112_8_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram528_run32 0 0 3 6 (133155045552677) true).map Grid.toRows)
private def box12112_8_gram528_right : Option (Grid 12) := box12112_8_gram528_rightRows.map Grid.ofRows
private theorem box12112_8_gram528_right_eq : splitChild? row12112Orientation.signs box12112_8_gram528_run32 0 0 3 6 (133155045552677) true = box12112_8_gram528_right := by decide +kernel

private def box12112_8_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram528_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b362b263b372b3627285b263b3627521b2637263a1947683916261326032))).map Grid.toRows)
private def box12112_8_gram529_run0 : Option (Grid 12) := box12112_8_gram529_run0Rows.map Grid.ofRows
private theorem box12112_8_gram529_run0_eq : (box12112_8_gram528_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b362b263b372b3627285b263b3627521b2637263a1947683916261326032)) = box12112_8_gram529_run0 := by decide +kernel

private theorem box12112_8_gram529_run : box12112_8_gram528_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b362b263b372b3627285b263b3627521b2637263a1947683916261326032) = box12112_8_gram529_run0 :=
  box12112_8_gram529_run0_eq

private def box12112_8_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram529_run0 0 0 2 8 (-132498433680413) false).map Grid.toRows)
private def box12112_8_gram529_left : Option (Grid 12) := box12112_8_gram529_leftRows.map Grid.ofRows
private theorem box12112_8_gram529_left_eq : splitChild? row12112Orientation.signs box12112_8_gram529_run0 0 0 2 8 (-132498433680413) false = box12112_8_gram529_left := by decide +kernel

private def box12112_8_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram529_run0 0 0 2 8 (-132498433680413) true).map Grid.toRows)
private def box12112_8_gram529_right : Option (Grid 12) := box12112_8_gram529_rightRows.map Grid.ofRows
private theorem box12112_8_gram529_right_eq : splitChild? row12112Orientation.signs box12112_8_gram529_run0 0 0 2 8 (-132498433680413) true = box12112_8_gram529_right := by decide +kernel

private def box12112_8_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram529_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_8_gram530_run0 : Option (Grid 12) := box12112_8_gram530_run0Rows.map Grid.ofRows
private theorem box12112_8_gram530_run0_eq : (box12112_8_gram529_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_8_gram530_run0 := by decide +kernel

private theorem box12112_8_gram530_run : box12112_8_gram529_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_8_gram530_run0 :=
  box12112_8_gram530_run0_eq

def box12112_8_gram530 : Tree 12 := .close 1 0x8032
private theorem box12112_8_gram530_checked : box12112_8_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram529_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram530_run (by decide +kernel)

private def box12112_8_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram529_right.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372b962b362b13243919271403193b672b3b873b263b372b962b3624391927193b672b3b263b982b372b962b362927172b3b873b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_8_gram531_run0 : Option (Grid 12) := box12112_8_gram531_run0Rows.map Grid.ofRows
private theorem box12112_8_gram531_run0_eq : (box12112_8_gram529_right.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372b962b362b13243919271403193b672b3b873b263b372b962b3624391927193b672b3b263b982b372b962b362927172b3b873b263b372b3627285b263b372b362)) = box12112_8_gram531_run0 := by decide +kernel

private def box12112_8_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram531_run0.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372))).map Grid.toRows)
private def box12112_8_gram531_run32 : Option (Grid 12) := box12112_8_gram531_run32Rows.map Grid.ofRows
private theorem box12112_8_gram531_run32_eq : (box12112_8_gram531_run0.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372)) = box12112_8_gram531_run32 := by decide +kernel

private def box12112_8_gram531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram531_run32.bind (run row12112Orientation.signs 3 0xb241b4214210))).map Grid.toRows)
private def box12112_8_gram531_run64 : Option (Grid 12) := box12112_8_gram531_run64Rows.map Grid.ofRows
private theorem box12112_8_gram531_run64_eq : (box12112_8_gram531_run32.bind (run row12112Orientation.signs 3 0xb241b4214210)) = box12112_8_gram531_run64 := by decide +kernel

private theorem box12112_8_gram531_run : box12112_8_gram529_right.bind (run row12112Orientation.signs 67 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372b962b362b13243919271403193b672b3b873b263b372b962b3624391927193b672b3b263b982b372b962b362927172b3b873b263b372b3627285b263b372b362) = box12112_8_gram531_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372b962b362b13243919271403193b672b3b873b263b372b962b3624391927193b672b3b263b982b372b962b362927172b3b873b263b372b3627285b263b372b362 box12112_8_gram531_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372 box12112_8_gram531_run32_eq (box12112_8_gram531_run64_eq))

def box12112_8_gram531 : Tree 12 := .close 67 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b063b372b172b362a1524391403184b0b480a2b893b6a8b572b3b873b263b063b582b372b962b362b13243919271403193b672b3b873b263b372b962b3624391927193b672b3b263b982b372b962b362927172b3b873b263b372b3627285b263b372b362
private theorem box12112_8_gram531_checked : box12112_8_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram529_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram531_run (by decide +kernel)

def box12112_8_gram529 : Tree 12 := .split 20 0xb263b372b362b263b372b362b263b372b3627285b263b3627521b2637263a1947683916261326032 2 8 (-132498433680413) box12112_8_gram530 box12112_8_gram531
private theorem box12112_8_gram529_checked : box12112_8_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram529_run box12112_8_gram529_left_eq box12112_8_gram529_right_eq box12112_8_gram530_checked box12112_8_gram531_checked

private def box12112_8_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram528_right.bind (run row12112Orientation.signs 32 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b5728572b3b583b8738673b073b563b263b063b36243918231762175216521b980b38793b6538672b3b8738673b2638163b063b3629162b06290626532613260327621))).map Grid.toRows)
private def box12112_8_gram532_run0 : Option (Grid 12) := box12112_8_gram532_run0Rows.map Grid.ofRows
private theorem box12112_8_gram532_run0_eq : (box12112_8_gram528_right.bind (run row12112Orientation.signs 32 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b5728572b3b583b8738673b073b563b263b063b36243918231762175216521b980b38793b6538672b3b8738673b2638163b063b3629162b06290626532613260327621)) = box12112_8_gram532_run0 := by decide +kernel

private def box12112_8_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram532_run0.bind (run row12112Orientation.signs 32 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b57285))).map Grid.toRows)
private def box12112_8_gram532_run32 : Option (Grid 12) := box12112_8_gram532_run32Rows.map Grid.ofRows
private theorem box12112_8_gram532_run32_eq : (box12112_8_gram532_run0.bind (run row12112Orientation.signs 32 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b57285)) = box12112_8_gram532_run32 := by decide +kernel

private def box12112_8_gram532_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram532_run32.bind (run row12112Orientation.signs 1 0xb194))).map Grid.toRows)
private def box12112_8_gram532_run64 : Option (Grid 12) := box12112_8_gram532_run64Rows.map Grid.ofRows
private theorem box12112_8_gram532_run64_eq : (box12112_8_gram532_run32.bind (run row12112Orientation.signs 1 0xb194)) = box12112_8_gram532_run64 := by decide +kernel

private theorem box12112_8_gram532_run : box12112_8_gram528_right.bind (run row12112Orientation.signs 65 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b5728572b3b583b8738673b073b563b263b063b36243918231762175216521b980b38793b6538672b3b8738673b2638163b063b3629162b06290626532613260327621) = box12112_8_gram532_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b5728572b3b583b8738673b073b563b263b063b36243918231762175216521b980b38793b6538672b3b8738673b2638163b063b3629162b06290626532613260327621 box12112_8_gram532_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b57285 box12112_8_gram532_run32_eq (box12112_8_gram532_run64_eq))

def box12112_8_gram532 : Tree 12 := .close 65 0xb194b172b962b421b4802130421032b642a57285b1a4a1947583b873b073b263b0638453b172b362a152b1325132439192714031b480a2b8b38793b65386a8b5728572b3b583b8738673b073b563b263b063b36243918231762175216521b980b38793b6538672b3b8738673b2638163b063b3629162b06290626532613260327621
private theorem box12112_8_gram532_checked : box12112_8_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram532_run (by decide +kernel)

def box12112_8_gram528 : Tree 12 := .split 35 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2634031b387b8734391b3629362513292715186b173b26386539162516265326132 3 6 (133155045552677) box12112_8_gram529 box12112_8_gram532
private theorem box12112_8_gram528_checked : box12112_8_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram528_run box12112_8_gram528_left_eq box12112_8_gram528_right_eq box12112_8_gram529_checked box12112_8_gram532_checked

private def box12112_8_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram527_right.bind (run row12112Orientation.signs 11 0x60536582638253625062865282656583608386736532))).map Grid.toRows)
private def box12112_8_gram533_run0 : Option (Grid 12) := box12112_8_gram533_run0Rows.map Grid.ofRows
private theorem box12112_8_gram533_run0_eq : (box12112_8_gram527_right.bind (run row12112Orientation.signs 11 0x60536582638253625062865282656583608386736532)) = box12112_8_gram533_run0 := by decide +kernel

private theorem box12112_8_gram533_run : box12112_8_gram527_right.bind (run row12112Orientation.signs 11 0x60536582638253625062865282656583608386736532) = box12112_8_gram533_run0 :=
  box12112_8_gram533_run0_eq

def box12112_8_gram533 : Tree 12 := .close 11 0x60536582638253625062865282656583608386736532
private theorem box12112_8_gram533_checked : box12112_8_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram533_run (by decide +kernel)

def box12112_8_gram527 : Tree 12 := .split 22 0x213032106582b062813260329271213032108673823176212130612032107283813261322130321072302130 3 6 (157253478608355) box12112_8_gram528 box12112_8_gram533
private theorem box12112_8_gram527_checked : box12112_8_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram527_run box12112_8_gram527_left_eq box12112_8_gram527_right_eq box12112_8_gram528_checked box12112_8_gram533_checked

def box12112_8_gram517 : Tree 12 := .split 1 0x3280 2 3 (77554305579231) box12112_8_gram518 box12112_8_gram527
private theorem box12112_8_gram517_checked : box12112_8_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram517_run box12112_8_gram517_left_eq box12112_8_gram517_right_eq box12112_8_gram518_checked box12112_8_gram527_checked

private theorem box12112_8_gram534_run : box12112_8_gram516_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram516_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram516_right

private def box12112_8_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram516_right 0 0 2 3 (84031411863967) false).map Grid.toRows)
private def box12112_8_gram534_left : Option (Grid 12) := box12112_8_gram534_leftRows.map Grid.ofRows
private theorem box12112_8_gram534_left_eq : splitChild? row12112Orientation.signs box12112_8_gram516_right 0 0 2 3 (84031411863967) false = box12112_8_gram534_left := by decide +kernel

private def box12112_8_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram516_right 0 0 2 3 (84031411863967) true).map Grid.toRows)
private def box12112_8_gram534_right : Option (Grid 12) := box12112_8_gram534_rightRows.map Grid.ofRows
private theorem box12112_8_gram534_right_eq : splitChild? row12112Orientation.signs box12112_8_gram516_right 0 0 2 3 (84031411863967) true = box12112_8_gram534_right := by decide +kernel

private def box12112_8_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram534_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362))).map Grid.toRows)
private def box12112_8_gram535_run0 : Option (Grid 12) := box12112_8_gram535_run0Rows.map Grid.ofRows
private theorem box12112_8_gram535_run0_eq : (box12112_8_gram534_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362)) = box12112_8_gram535_run0 := by decide +kernel

private theorem box12112_8_gram535_run : box12112_8_gram534_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362) = box12112_8_gram535_run0 :=
  box12112_8_gram535_run0_eq

private def box12112_8_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram535_run0 0 0 3 6 (157253478608355) false).map Grid.toRows)
private def box12112_8_gram535_left : Option (Grid 12) := box12112_8_gram535_leftRows.map Grid.ofRows
private theorem box12112_8_gram535_left_eq : splitChild? row12112Orientation.signs box12112_8_gram535_run0 0 0 3 6 (157253478608355) false = box12112_8_gram535_left := by decide +kernel

private def box12112_8_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram535_run0 0 0 3 6 (157253478608355) true).map Grid.toRows)
private def box12112_8_gram535_right : Option (Grid 12) := box12112_8_gram535_rightRows.map Grid.ofRows
private theorem box12112_8_gram535_right_eq : splitChild? row12112Orientation.signs box12112_8_gram535_run0 0 0 3 6 (157253478608355) true = box12112_8_gram535_right := by decide +kernel

private def box12112_8_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram535_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_8_gram536_run0 : Option (Grid 12) := box12112_8_gram536_run0Rows.map Grid.ofRows
private theorem box12112_8_gram536_run0_eq : (box12112_8_gram535_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_8_gram536_run0 := by decide +kernel

private def box12112_8_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram536_run0.bind (run row12112Orientation.signs 8 0xb38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_8_gram536_run32 : Option (Grid 12) := box12112_8_gram536_run32Rows.map Grid.ofRows
private theorem box12112_8_gram536_run32_eq : (box12112_8_gram536_run0.bind (run row12112Orientation.signs 8 0xb38732b6b873b263b362b38732b6b873)) = box12112_8_gram536_run32 := by decide +kernel

private theorem box12112_8_gram536_run : box12112_8_gram535_left.bind (run row12112Orientation.signs 40 0xb38732b6b873b263b362b38732b6b873b263b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_8_gram536_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb38732b6b873b263b362b38732b6b873b263b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 box12112_8_gram536_run0_eq (box12112_8_gram536_run32_eq)

private def box12112_8_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram536_run32 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram536_left : Option (Grid 12) := box12112_8_gram536_leftRows.map Grid.ofRows
private theorem box12112_8_gram536_left_eq : splitChild? row12112Orientation.signs box12112_8_gram536_run32 0 0 2 8 (-64791291125861) false = box12112_8_gram536_left := by decide +kernel

private def box12112_8_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram536_run32 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram536_right : Option (Grid 12) := box12112_8_gram536_rightRows.map Grid.ofRows
private theorem box12112_8_gram536_right_eq : splitChild? row12112Orientation.signs box12112_8_gram536_run32 0 0 2 8 (-64791291125861) true = box12112_8_gram536_right := by decide +kernel

private def box12112_8_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram536_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_8_gram537_run0 : Option (Grid 12) := box12112_8_gram537_run0Rows.map Grid.ofRows
private theorem box12112_8_gram537_run0_eq : (box12112_8_gram536_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_8_gram537_run0 := by decide +kernel

private def box12112_8_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram537_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_8_gram537_run32 : Option (Grid 12) := box12112_8_gram537_run32Rows.map Grid.ofRows
private theorem box12112_8_gram537_run32_eq : (box12112_8_gram537_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_8_gram537_run32 := by decide +kernel

private theorem box12112_8_gram537_run : box12112_8_gram536_left.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_8_gram537_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_8_gram537_run0_eq (box12112_8_gram537_run32_eq)

private def box12112_8_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram537_run32 0 0 2 3 (56798527937594) false).map Grid.toRows)
private def box12112_8_gram537_left : Option (Grid 12) := box12112_8_gram537_leftRows.map Grid.ofRows
private theorem box12112_8_gram537_left_eq : splitChild? row12112Orientation.signs box12112_8_gram537_run32 0 0 2 3 (56798527937594) false = box12112_8_gram537_left := by decide +kernel

private def box12112_8_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram537_run32 0 0 2 3 (56798527937594) true).map Grid.toRows)
private def box12112_8_gram537_right : Option (Grid 12) := box12112_8_gram537_rightRows.map Grid.ofRows
private theorem box12112_8_gram537_right_eq : splitChild? row12112Orientation.signs box12112_8_gram537_run32 0 0 2 3 (56798527937594) true = box12112_8_gram537_right := by decide +kernel

private def box12112_8_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram537_left.bind (run row12112Orientation.signs 8 0xb28682b3b283b873b3628652b8326532))).map Grid.toRows)
private def box12112_8_gram538_run0 : Option (Grid 12) := box12112_8_gram538_run0Rows.map Grid.ofRows
private theorem box12112_8_gram538_run0_eq : (box12112_8_gram537_left.bind (run row12112Orientation.signs 8 0xb28682b3b283b873b3628652b8326532)) = box12112_8_gram538_run0 := by decide +kernel

private theorem box12112_8_gram538_run : box12112_8_gram537_left.bind (run row12112Orientation.signs 8 0xb28682b3b283b873b3628652b8326532) = box12112_8_gram538_run0 :=
  box12112_8_gram538_run0_eq

def box12112_8_gram538 : Tree 12 := .close 8 0xb28682b3b283b873b3628652b8326532
private theorem box12112_8_gram538_checked : box12112_8_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram538_run (by decide +kernel)

private def box12112_8_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram537_right.bind (run row12112Orientation.signs 17 0x32103287728321837280823072308130708370638162806286526532613260322130))).map Grid.toRows)
private def box12112_8_gram539_run0 : Option (Grid 12) := box12112_8_gram539_run0Rows.map Grid.ofRows
private theorem box12112_8_gram539_run0_eq : (box12112_8_gram537_right.bind (run row12112Orientation.signs 17 0x32103287728321837280823072308130708370638162806286526532613260322130)) = box12112_8_gram539_run0 := by decide +kernel

private theorem box12112_8_gram539_run : box12112_8_gram537_right.bind (run row12112Orientation.signs 17 0x32103287728321837280823072308130708370638162806286526532613260322130) = box12112_8_gram539_run0 :=
  box12112_8_gram539_run0_eq

def box12112_8_gram539 : Tree 12 := .close 17 0x32103287728321837280823072308130708370638162806286526532613260322130
private theorem box12112_8_gram539_checked : box12112_8_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram537_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram539_run (by decide +kernel)

def box12112_8_gram537 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 2 3 (56798527937594) box12112_8_gram538 box12112_8_gram539
private theorem box12112_8_gram537_checked : box12112_8_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram537_run box12112_8_gram537_left_eq box12112_8_gram537_right_eq box12112_8_gram538_checked box12112_8_gram539_checked

private def box12112_8_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram536_right.bind (run row12112Orientation.signs 3 0xb863b8328620))).map Grid.toRows)
private def box12112_8_gram540_run0 : Option (Grid 12) := box12112_8_gram540_run0Rows.map Grid.ofRows
private theorem box12112_8_gram540_run0_eq : (box12112_8_gram536_right.bind (run row12112Orientation.signs 3 0xb863b8328620)) = box12112_8_gram540_run0 := by decide +kernel

private theorem box12112_8_gram540_run : box12112_8_gram536_right.bind (run row12112Orientation.signs 3 0xb863b8328620) = box12112_8_gram540_run0 :=
  box12112_8_gram540_run0_eq

def box12112_8_gram540 : Tree 12 := .close 3 0xb863b8328620
private theorem box12112_8_gram540_checked : box12112_8_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram540_run (by decide +kernel)

def box12112_8_gram536 : Tree 12 := .split 40 0xb38732b6b873b263b362b38732b6b873b263b3626032b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-64791291125861) box12112_8_gram537 box12112_8_gram540
private theorem box12112_8_gram536_checked : box12112_8_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram536_run box12112_8_gram536_left_eq box12112_8_gram536_right_eq box12112_8_gram537_checked box12112_8_gram540_checked

private def box12112_8_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram535_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673))).map Grid.toRows)
private def box12112_8_gram541_run0 : Option (Grid 12) := box12112_8_gram541_run0Rows.map Grid.ofRows
private theorem box12112_8_gram541_run0_eq : (box12112_8_gram535_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673)) = box12112_8_gram541_run0 := by decide +kernel

private theorem box12112_8_gram541_run : box12112_8_gram535_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673) = box12112_8_gram541_run0 :=
  box12112_8_gram541_run0_eq

def box12112_8_gram541 : Tree 12 := .close 9 0x2183816261326130213032b6b38660838673
private theorem box12112_8_gram541_checked : box12112_8_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram541_run (by decide +kernel)

def box12112_8_gram535 : Tree 12 := .split 5 0xb387b873b387b873b362 3 6 (157253478608355) box12112_8_gram536 box12112_8_gram541
private theorem box12112_8_gram535_checked : box12112_8_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram535_run box12112_8_gram535_left_eq box12112_8_gram535_right_eq box12112_8_gram536_checked box12112_8_gram541_checked

private def box12112_8_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram534_right.bind (run row12112Orientation.signs 31 0x8162613260328231213032108673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130))).map Grid.toRows)
private def box12112_8_gram542_run0 : Option (Grid 12) := box12112_8_gram542_run0Rows.map Grid.ofRows
private theorem box12112_8_gram542_run0_eq : (box12112_8_gram534_right.bind (run row12112Orientation.signs 31 0x8162613260328231213032108673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130)) = box12112_8_gram542_run0 := by decide +kernel

private theorem box12112_8_gram542_run : box12112_8_gram534_right.bind (run row12112Orientation.signs 31 0x8162613260328231213032108673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130) = box12112_8_gram542_run0 :=
  box12112_8_gram542_run0_eq

private def box12112_8_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram542_run0 0 0 3 6 (157253478608355) false).map Grid.toRows)
private def box12112_8_gram542_left : Option (Grid 12) := box12112_8_gram542_leftRows.map Grid.ofRows
private theorem box12112_8_gram542_left_eq : splitChild? row12112Orientation.signs box12112_8_gram542_run0 0 0 3 6 (157253478608355) false = box12112_8_gram542_left := by decide +kernel

private def box12112_8_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram542_run0 0 0 3 6 (157253478608355) true).map Grid.toRows)
private def box12112_8_gram542_right : Option (Grid 12) := box12112_8_gram542_rightRows.map Grid.ofRows
private theorem box12112_8_gram542_right_eq : splitChild? row12112Orientation.signs box12112_8_gram542_run0 0 0 3 6 (157253478608355) true = box12112_8_gram542_right := by decide +kernel

private def box12112_8_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram542_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b263b362906243914031936291624391927172318621b1206120b387a19471837083b873b2637263b06370636082b36293629162816280626132603292718231))).map Grid.toRows)
private def box12112_8_gram543_run0 : Option (Grid 12) := box12112_8_gram543_run0Rows.map Grid.ofRows
private theorem box12112_8_gram543_run0_eq : (box12112_8_gram542_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b263b362906243914031936291624391927172318621b1206120b387a19471837083b873b2637263b06370636082b36293629162816280626132603292718231)) = box12112_8_gram543_run0 := by decide +kernel

private def box12112_8_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram543_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873))).map Grid.toRows)
private def box12112_8_gram543_run32 : Option (Grid 12) := box12112_8_gram543_run32Rows.map Grid.ofRows
private theorem box12112_8_gram543_run32_eq : (box12112_8_gram543_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873)) = box12112_8_gram543_run32 := by decide +kernel

private def box12112_8_gram543_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram543_run32.bind (run row12112Orientation.signs 15 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230))).map Grid.toRows)
private def box12112_8_gram543_run64 : Option (Grid 12) := box12112_8_gram543_run64Rows.map Grid.ofRows
private theorem box12112_8_gram543_run64_eq : (box12112_8_gram543_run32.bind (run row12112Orientation.signs 15 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230)) = box12112_8_gram543_run64 := by decide +kernel

private theorem box12112_8_gram543_run : box12112_8_gram542_left.bind (run row12112Orientation.signs 79 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b263b362906243914031936291624391927172318621b1206120b387a19471837083b873b2637263b06370636082b36293629162816280626132603292718231) = box12112_8_gram543_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b263b362906243914031936291624391927172318621b1206120b387a19471837083b873b2637263b06370636082b36293629162816280626132603292718231 box12112_8_gram543_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873 box12112_8_gram543_run32_eq (box12112_8_gram543_run64_eq))

def box12112_8_gram543 : Tree 12 := .close 79 0xb172b142b241b42142304296b1a4b263b172b362a1424031432164804230b3874296b873b263b362b43240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b3629071403143214210b387b873b263b362906243914031936291624391927172318621b1206120b387a19471837083b873b2637263b06370636082b36293629162816280626132603292718231
private theorem box12112_8_gram543_checked : box12112_8_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram543_run (by decide +kernel)

private def box12112_8_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram542_right.bind (run row12112Orientation.signs 4 0x6083608282318630))).map Grid.toRows)
private def box12112_8_gram544_run0 : Option (Grid 12) := box12112_8_gram544_run0Rows.map Grid.ofRows
private theorem box12112_8_gram544_run0_eq : (box12112_8_gram542_right.bind (run row12112Orientation.signs 4 0x6083608282318630)) = box12112_8_gram544_run0 := by decide +kernel

private theorem box12112_8_gram544_run : box12112_8_gram542_right.bind (run row12112Orientation.signs 4 0x6083608282318630) = box12112_8_gram544_run0 :=
  box12112_8_gram544_run0_eq

def box12112_8_gram544 : Tree 12 := .close 4 0x6083608282318630
private theorem box12112_8_gram544_checked : box12112_8_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram542_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram544_run (by decide +kernel)

def box12112_8_gram542 : Tree 12 := .split 31 0x8162613260328231213032108673816282317621213032107283613282312130321086738162763261322130612032107283867321303210425372302130 3 6 (157253478608355) box12112_8_gram543 box12112_8_gram544
private theorem box12112_8_gram542_checked : box12112_8_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram534_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram542_run box12112_8_gram542_left_eq box12112_8_gram542_right_eq box12112_8_gram543_checked box12112_8_gram544_checked

def box12112_8_gram534 : Tree 12 := .split 0 0x0 2 3 (84031411863967) box12112_8_gram535 box12112_8_gram542
private theorem box12112_8_gram534_checked : box12112_8_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram534_run box12112_8_gram534_left_eq box12112_8_gram534_right_eq box12112_8_gram535_checked box12112_8_gram542_checked

def box12112_8_gram516 : Tree 12 := .split 0 0x0 2 8 (-111677642323811) box12112_8_gram517 box12112_8_gram534
theorem box12112_8_gram516_checked : box12112_8_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram516_run box12112_8_gram516_left_eq box12112_8_gram516_right_eq box12112_8_gram517_checked box12112_8_gram534_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
