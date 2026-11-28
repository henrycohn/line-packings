module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram809_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_24_gram810_run0 : Option (Grid 12) := box12112_24_gram810_run0Rows.map Grid.ofRows
private theorem box12112_24_gram810_run0_eq : (box12112_24_gram809_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_24_gram810_run0 := by decide +kernel

private theorem box12112_24_gram810_run : box12112_24_gram809_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_24_gram810_run0 :=
  box12112_24_gram810_run0_eq

private def box12112_24_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram810_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram810_left : Option (Grid 12) := box12112_24_gram810_leftRows.map Grid.ofRows
private theorem box12112_24_gram810_left_eq : splitChild? row12112Orientation.signs box12112_24_gram810_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram810_left := by decide +kernel

private def box12112_24_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram810_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram810_right : Option (Grid 12) := box12112_24_gram810_rightRows.map Grid.ofRows
private theorem box12112_24_gram810_right_eq : splitChild? row12112Orientation.signs box12112_24_gram810_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram810_right := by decide +kernel

private def box12112_24_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram810_left.bind (run row12112Orientation.signs 3 0xb162b263a285))).map Grid.toRows)
private def box12112_24_gram811_run0 : Option (Grid 12) := box12112_24_gram811_run0Rows.map Grid.ofRows
private theorem box12112_24_gram811_run0_eq : (box12112_24_gram810_left.bind (run row12112Orientation.signs 3 0xb162b263a285)) = box12112_24_gram811_run0 := by decide +kernel

private theorem box12112_24_gram811_run : box12112_24_gram810_left.bind (run row12112Orientation.signs 3 0xb162b263a285) = box12112_24_gram811_run0 :=
  box12112_24_gram811_run0_eq

private def box12112_24_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram811_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram811_left : Option (Grid 12) := box12112_24_gram811_leftRows.map Grid.ofRows
private theorem box12112_24_gram811_left_eq : splitChild? row12112Orientation.signs box12112_24_gram811_run0 0 0 2 3 (64986229860836) false = box12112_24_gram811_left := by decide +kernel

private def box12112_24_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram811_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram811_right : Option (Grid 12) := box12112_24_gram811_rightRows.map Grid.ofRows
private theorem box12112_24_gram811_right_eq : splitChild? row12112Orientation.signs box12112_24_gram811_run0 0 0 2 3 (64986229860836) true = box12112_24_gram811_right := by decide +kernel

private def box12112_24_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram811_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372927172857521728351322130))).map Grid.toRows)
private def box12112_24_gram812_run0 : Option (Grid 12) := box12112_24_gram812_run0Rows.map Grid.ofRows
private theorem box12112_24_gram812_run0_eq : (box12112_24_gram811_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372927172857521728351322130)) = box12112_24_gram812_run0 := by decide +kernel

private theorem box12112_24_gram812_run : box12112_24_gram811_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372927172857521728351322130) = box12112_24_gram812_run0 :=
  box12112_24_gram812_run0_eq

private def box12112_24_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram812_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram812_left : Option (Grid 12) := box12112_24_gram812_leftRows.map Grid.ofRows
private theorem box12112_24_gram812_left_eq : splitChild? row12112Orientation.signs box12112_24_gram812_run0 0 0 3 6 (78370006716073) false = box12112_24_gram812_left := by decide +kernel

private def box12112_24_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram812_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram812_right : Option (Grid 12) := box12112_24_gram812_rightRows.map Grid.ofRows
private theorem box12112_24_gram812_right_eq : splitChild? row12112Orientation.signs box12112_24_gram812_run0 0 0 3 6 (78370006716073) true = box12112_24_gram812_right := by decide +kernel

private def box12112_24_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram812_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram813_run0 : Option (Grid 12) := box12112_24_gram813_run0Rows.map Grid.ofRows
private theorem box12112_24_gram813_run0_eq : (box12112_24_gram812_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram813_run0 := by decide +kernel

private theorem box12112_24_gram813_run : box12112_24_gram812_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram813_run0 :=
  box12112_24_gram813_run0_eq

private def box12112_24_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram813_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram813_left : Option (Grid 12) := box12112_24_gram813_leftRows.map Grid.ofRows
private theorem box12112_24_gram813_left_eq : splitChild? row12112Orientation.signs box12112_24_gram813_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram813_left := by decide +kernel

private def box12112_24_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram813_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram813_right : Option (Grid 12) := box12112_24_gram813_rightRows.map Grid.ofRows
private theorem box12112_24_gram813_right_eq : splitChild? row12112Orientation.signs box12112_24_gram813_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram813_right := by decide +kernel

private def box12112_24_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram813_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram814_run0 : Option (Grid 12) := box12112_24_gram814_run0Rows.map Grid.ofRows
private theorem box12112_24_gram814_run0_eq : (box12112_24_gram813_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram814_run0 := by decide +kernel

private theorem box12112_24_gram814_run : box12112_24_gram813_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram814_run0 :=
  box12112_24_gram814_run0_eq

def box12112_24_gram814 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram814_checked : box12112_24_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram813_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram814_run (by decide +kernel)

private def box12112_24_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram813_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251532151baa152b132a2b14210b1a5b563b263b372a152b132a2b14031b1a5b563b263b372b362b1324391b263b372b3629362a194b263b3729172713292717285))).map Grid.toRows)
private def box12112_24_gram815_run0 : Option (Grid 12) := box12112_24_gram815_run0Rows.map Grid.ofRows
private theorem box12112_24_gram815_run0_eq : (box12112_24_gram813_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251532151baa152b132a2b14210b1a5b563b263b372a152b132a2b14031b1a5b563b263b372b362b1324391b263b372b3629362a194b263b3729172713292717285)) = box12112_24_gram815_run0 := by decide +kernel

private def box12112_24_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram815_run0.bind (run row12112Orientation.signs 17 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251))).map Grid.toRows)
private def box12112_24_gram815_run32 : Option (Grid 12) := box12112_24_gram815_run32Rows.map Grid.ofRows
private theorem box12112_24_gram815_run32_eq : (box12112_24_gram815_run0.bind (run row12112Orientation.signs 17 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251)) = box12112_24_gram815_run32 := by decide +kernel

private theorem box12112_24_gram815_run : box12112_24_gram813_right.bind (run row12112Orientation.signs 49 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251532151baa152b132a2b14210b1a5b563b263b372a152b132a2b14031b1a5b563b263b372b362b1324391b263b372b3629362a194b263b3729172713292717285) = box12112_24_gram815_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251532151baa152b132a2b14210b1a5b563b263b372a152b132a2b14031b1a5b563b263b372b362b1324391b263b372b3629362a194b263b3729172713292717285 box12112_24_gram815_run0_eq (box12112_24_gram815_run32_eq)

def box12112_24_gram815 : Tree 12 := .close 49 0xb142b432b13242b143514251b32154ba51bab1a5b563b372a1526532b432a2b14251532151baa152b132a2b14210b1a5b563b263b372a152b132a2b14031b1a5b563b263b372b362b1324391b263b372b3629362a194b263b3729172713292717285
private theorem box12112_24_gram815_checked : box12112_24_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram813_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram815_run (by decide +kernel)

def box12112_24_gram813 : Tree 12 := .split 1 0x6532 2 8 (-151587809946826) box12112_24_gram814 box12112_24_gram815
private theorem box12112_24_gram813_checked : box12112_24_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram812_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram813_run box12112_24_gram813_left_eq box12112_24_gram813_right_eq box12112_24_gram814_checked box12112_24_gram815_checked

private def box12112_24_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram812_right.bind (run row12112Orientation.signs 32 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285b873b5637563b26376b2b372b362a152a2b8a3b7a8b57285b873b5637563b26376b2b372b3624391a7217285a1947563b26376b2b372b3629362916265326132))).map Grid.toRows)
private def box12112_24_gram816_run0 : Option (Grid 12) := box12112_24_gram816_run0Rows.map Grid.ofRows
private theorem box12112_24_gram816_run0_eq : (box12112_24_gram812_right.bind (run row12112Orientation.signs 32 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285b873b5637563b26376b2b372b362a152a2b8a3b7a8b57285b873b5637563b26376b2b372b3624391a7217285a1947563b26376b2b372b3629362916265326132)) = box12112_24_gram816_run0 := by decide +kernel

private def box12112_24_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram816_run0.bind (run row12112Orientation.signs 32 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285))).map Grid.toRows)
private def box12112_24_gram816_run32 : Option (Grid 12) := box12112_24_gram816_run32Rows.map Grid.ofRows
private theorem box12112_24_gram816_run32_eq : (box12112_24_gram816_run0.bind (run row12112Orientation.signs 32 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285)) = box12112_24_gram816_run32 := by decide +kernel

private def box12112_24_gram816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram816_run32.bind (run row12112Orientation.signs 9 0xb154b5a354a3a3b2b432a2b1a251a3215321))).map Grid.toRows)
private def box12112_24_gram816_run64 : Option (Grid 12) := box12112_24_gram816_run64Rows.map Grid.ofRows
private theorem box12112_24_gram816_run64_eq : (box12112_24_gram816_run32.bind (run row12112Orientation.signs 9 0xb154b5a354a3a3b2b432a2b1a251a3215321)) = box12112_24_gram816_run64 := by decide +kernel

private theorem box12112_24_gram816_run : box12112_24_gram812_right.bind (run row12112Orientation.signs 73 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285b873b5637563b26376b2b372b362a152a2b8a3b7a8b57285b873b5637563b26376b2b372b3624391a7217285a1947563b26376b2b372b3629362916265326132) = box12112_24_gram816_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285b873b5637563b26376b2b372b362a152a2b8a3b7a8b57285b873b5637563b26376b2b372b3624391a7217285a1947563b26376b2b372b3629362916265326132 box12112_24_gram816_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285 box12112_24_gram816_run32_eq (box12112_24_gram816_run64_eq))

def box12112_24_gram816 : Tree 12 := .close 73 0xb154b5a354a3a3b2b432a2b1a251a32153214321421054ba51ba42a5b1a5a165a6b3a2b3b563a253a6b2b372a321532151baa3b8a2b8a8b5b563b263a253b372b362a152b1324031a321a3b8a2b8a8b57285b873b5637563b26376b2b372b362a152a2b8a3b7a8b57285b873b5637563b26376b2b372b3624391a7217285a1947563b26376b2b372b3629362916265326132
private theorem box12112_24_gram816_checked : box12112_24_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram812_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram816_run (by decide +kernel)

def box12112_24_gram812 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372927172857521728351322130 3 6 (78370006716073) box12112_24_gram813 box12112_24_gram816
private theorem box12112_24_gram812_checked : box12112_24_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram811_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram812_run box12112_24_gram812_left_eq box12112_24_gram812_right_eq box12112_24_gram813_checked box12112_24_gram816_checked

private def box12112_24_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram811_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram817_run0 : Option (Grid 12) := box12112_24_gram817_run0Rows.map Grid.ofRows
private theorem box12112_24_gram817_run0_eq : (box12112_24_gram811_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram817_run0 := by decide +kernel

private theorem box12112_24_gram817_run : box12112_24_gram811_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram817_run0 :=
  box12112_24_gram817_run0_eq

def box12112_24_gram817 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram817_checked : box12112_24_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram817_run (by decide +kernel)

def box12112_24_gram811 : Tree 12 := .split 3 0xb162b263a285 2 3 (64986229860836) box12112_24_gram812 box12112_24_gram817
private theorem box12112_24_gram811_checked : box12112_24_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram811_run box12112_24_gram811_left_eq box12112_24_gram811_right_eq box12112_24_gram812_checked box12112_24_gram817_checked

private theorem box12112_24_gram818_run : box12112_24_gram810_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram810_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram810_right

private def box12112_24_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram810_right 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram818_left : Option (Grid 12) := box12112_24_gram818_leftRows.map Grid.ofRows
private theorem box12112_24_gram818_left_eq : splitChild? row12112Orientation.signs box12112_24_gram810_right 0 0 2 3 (64986229860836) false = box12112_24_gram818_left := by decide +kernel

private def box12112_24_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram810_right 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram818_right : Option (Grid 12) := box12112_24_gram818_rightRows.map Grid.ofRows
private theorem box12112_24_gram818_right_eq : splitChild? row12112Orientation.signs box12112_24_gram810_right 0 0 2 3 (64986229860836) true = box12112_24_gram818_right := by decide +kernel

private def box12112_24_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram818_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b372b16072857563b2637263b0636532513260322130))).map Grid.toRows)
private def box12112_24_gram819_run0 : Option (Grid 12) := box12112_24_gram819_run0Rows.map Grid.ofRows
private theorem box12112_24_gram819_run0_eq : (box12112_24_gram818_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b372b16072857563b2637263b0636532513260322130)) = box12112_24_gram819_run0 := by decide +kernel

private theorem box12112_24_gram819_run : box12112_24_gram818_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729271b263b372b16072857563b2637263b0636532513260322130) = box12112_24_gram819_run0 :=
  box12112_24_gram819_run0_eq

private def box12112_24_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram819_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram819_left : Option (Grid 12) := box12112_24_gram819_leftRows.map Grid.ofRows
private theorem box12112_24_gram819_left_eq : splitChild? row12112Orientation.signs box12112_24_gram819_run0 0 0 3 6 (78370006716073) false = box12112_24_gram819_left := by decide +kernel

private def box12112_24_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram819_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram819_right : Option (Grid 12) := box12112_24_gram819_rightRows.map Grid.ofRows
private theorem box12112_24_gram819_right_eq : splitChild? row12112Orientation.signs box12112_24_gram819_run0 0 0 3 6 (78370006716073) true = box12112_24_gram819_right := by decide +kernel

private def box12112_24_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram819_left.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b37272857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_24_gram820_run0 : Option (Grid 12) := box12112_24_gram820_run0Rows.map Grid.ofRows
private theorem box12112_24_gram820_run0_eq : (box12112_24_gram819_left.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b37272857563b2637263a1947683916265326132)) = box12112_24_gram820_run0 := by decide +kernel

private theorem box12112_24_gram820_run : box12112_24_gram819_left.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b37272857563b2637263a1947683916265326132) = box12112_24_gram820_run0 :=
  box12112_24_gram820_run0_eq

private def box12112_24_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram820_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram820_left : Option (Grid 12) := box12112_24_gram820_leftRows.map Grid.ofRows
private theorem box12112_24_gram820_left_eq : splitChild? row12112Orientation.signs box12112_24_gram820_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram820_left := by decide +kernel

private def box12112_24_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram820_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram820_right : Option (Grid 12) := box12112_24_gram820_rightRows.map Grid.ofRows
private theorem box12112_24_gram820_right_eq : splitChild? row12112Orientation.signs box12112_24_gram820_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram820_right := by decide +kernel

private def box12112_24_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram820_left.bind (run row12112Orientation.signs 6 0xb132b372b263b37272857283))).map Grid.toRows)
private def box12112_24_gram821_run0 : Option (Grid 12) := box12112_24_gram821_run0Rows.map Grid.ofRows
private theorem box12112_24_gram821_run0_eq : (box12112_24_gram820_left.bind (run row12112Orientation.signs 6 0xb132b372b263b37272857283)) = box12112_24_gram821_run0 := by decide +kernel

private theorem box12112_24_gram821_run : box12112_24_gram820_left.bind (run row12112Orientation.signs 6 0xb132b372b263b37272857283) = box12112_24_gram821_run0 :=
  box12112_24_gram821_run0_eq

private def box12112_24_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram821_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram821_left : Option (Grid 12) := box12112_24_gram821_leftRows.map Grid.ofRows
private theorem box12112_24_gram821_left_eq : splitChild? row12112Orientation.signs box12112_24_gram821_run0 0 0 2 3 (58586551798106) false = box12112_24_gram821_left := by decide +kernel

private def box12112_24_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram821_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram821_right : Option (Grid 12) := box12112_24_gram821_rightRows.map Grid.ofRows
private theorem box12112_24_gram821_right_eq : splitChild? row12112Orientation.signs box12112_24_gram821_run0 0 0 2 3 (58586551798106) true = box12112_24_gram821_right := by decide +kernel

private def box12112_24_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram821_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391626532613251322130))).map Grid.toRows)
private def box12112_24_gram822_run0 : Option (Grid 12) := box12112_24_gram822_run0Rows.map Grid.ofRows
private theorem box12112_24_gram822_run0_eq : (box12112_24_gram821_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391626532613251322130)) = box12112_24_gram822_run0 := by decide +kernel

private theorem box12112_24_gram822_run : box12112_24_gram821_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391626532613251322130) = box12112_24_gram822_run0 :=
  box12112_24_gram822_run0_eq

def box12112_24_gram822 : Tree 12 := .close 8 0xb1a5a194b56391626532613251322130
private theorem box12112_24_gram822_checked : box12112_24_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram821_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram822_run (by decide +kernel)

private def box12112_24_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram821_right.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5639162a1526532b13261325132a2b12130))).map Grid.toRows)
private def box12112_24_gram823_run0 : Option (Grid 12) := box12112_24_gram823_run0Rows.map Grid.ofRows
private theorem box12112_24_gram823_run0_eq : (box12112_24_gram821_right.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5639162a1526532b13261325132a2b12130)) = box12112_24_gram823_run0 := by decide +kernel

private theorem box12112_24_gram823_run : box12112_24_gram821_right.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5639162a1526532b13261325132a2b12130) = box12112_24_gram823_run0 :=
  box12112_24_gram823_run0_eq

def box12112_24_gram823 : Tree 12 := .close 12 0x51bab1a5a194b5639162a1526532b13261325132a2b12130
private theorem box12112_24_gram823_checked : box12112_24_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram821_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram823_run (by decide +kernel)

def box12112_24_gram821 : Tree 12 := .split 6 0xb132b372b263b37272857283 2 3 (58586551798106) box12112_24_gram822 box12112_24_gram823
private theorem box12112_24_gram821_checked : box12112_24_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram820_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram821_run box12112_24_gram821_left_eq box12112_24_gram821_right_eq box12112_24_gram822_checked box12112_24_gram823_checked

private def box12112_24_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram820_right.bind (run row12112Orientation.signs 30 0x514254b142b1b5714251b521752151ba21b754969586b1a5b563b263b372b1728652a152653271325132a2b8a8b57283b873b563b2635382b372b832))).map Grid.toRows)
private def box12112_24_gram824_run0 : Option (Grid 12) := box12112_24_gram824_run0Rows.map Grid.ofRows
private theorem box12112_24_gram824_run0_eq : (box12112_24_gram820_right.bind (run row12112Orientation.signs 30 0x514254b142b1b5714251b521752151ba21b754969586b1a5b563b263b372b1728652a152653271325132a2b8a8b57283b873b563b2635382b372b832)) = box12112_24_gram824_run0 := by decide +kernel

private theorem box12112_24_gram824_run : box12112_24_gram820_right.bind (run row12112Orientation.signs 30 0x514254b142b1b5714251b521752151ba21b754969586b1a5b563b263b372b1728652a152653271325132a2b8a8b57283b873b563b2635382b372b832) = box12112_24_gram824_run0 :=
  box12112_24_gram824_run0_eq

def box12112_24_gram824 : Tree 12 := .close 30 0x514254b142b1b5714251b521752151ba21b754969586b1a5b563b263b372b1728652a152653271325132a2b8a8b57283b873b563b2635382b372b832
private theorem box12112_24_gram824_checked : box12112_24_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram824_run (by decide +kernel)

def box12112_24_gram820 : Tree 12 := .split 17 0xb263b372b362b263b372b362b263b37272857563b2637263a1947683916265326132 2 8 (-128860601135486) box12112_24_gram821 box12112_24_gram824
private theorem box12112_24_gram820_checked : box12112_24_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram819_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram820_run box12112_24_gram820_left_eq box12112_24_gram820_right_eq box12112_24_gram821_checked box12112_24_gram824_checked

private def box12112_24_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram819_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152b132713292714031b980a2b8a8b5728572b3b873b5637563b263b063b372b36243917285a19476837563b2637263b372b36293629162b0629062653261326032))).map Grid.toRows)
private def box12112_24_gram825_run0 : Option (Grid 12) := box12112_24_gram825_run0Rows.map Grid.ofRows
private theorem box12112_24_gram825_run0_eq : (box12112_24_gram819_right.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152b132713292714031b980a2b8a8b5728572b3b873b5637563b263b063b372b36243917285a19476837563b2637263b372b36293629162b0629062653261326032)) = box12112_24_gram825_run0 := by decide +kernel

private def box12112_24_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram825_run0.bind (run row12112Orientation.signs 30 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152))).map Grid.toRows)
private def box12112_24_gram825_run32 : Option (Grid 12) := box12112_24_gram825_run32Rows.map Grid.ofRows
private theorem box12112_24_gram825_run32_eq : (box12112_24_gram825_run0.bind (run row12112Orientation.signs 30 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152)) = box12112_24_gram825_run32 := by decide +kernel

private theorem box12112_24_gram825_run : box12112_24_gram819_right.bind (run row12112Orientation.signs 62 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152b132713292714031b980a2b8a8b5728572b3b873b5637563b263b063b372b36243917285a19476837563b2637263b372b36293629162b0629062653261326032) = box12112_24_gram825_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152b132713292714031b980a2b8a8b5728572b3b873b5637563b263b063b372b36243917285a19476837563b2637263b372b36293629162b0629062653261326032 box12112_24_gram825_run0_eq (box12112_24_gram825_run32_eq)

def box12112_24_gram825 : Tree 12 := .close 62 0x51bab1a4a194b563a1b2b3729172b362a152b432b13271324391a2515321421051baa2b893b6a8b542a572b3b873b563b263b372b172b3629362a152b132713292714031b980a2b8a8b5728572b3b873b5637563b263b063b372b36243917285a19476837563b2637263b372b36293629162b0629062653261326032
private theorem box12112_24_gram825_checked : box12112_24_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram819_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram825_run (by decide +kernel)

def box12112_24_gram819 : Tree 12 := .split 17 0xb263b372b263b3729271b263b372b16072857563b2637263b0636532513260322130 3 6 (78370006716073) box12112_24_gram820 box12112_24_gram825
private theorem box12112_24_gram819_checked : box12112_24_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram818_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram819_run box12112_24_gram819_left_eq box12112_24_gram819_right_eq box12112_24_gram820_checked box12112_24_gram825_checked

private def box12112_24_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram818_right.bind (run row12112Orientation.signs 8 0x9271b1607283b0634253513260322130))).map Grid.toRows)
private def box12112_24_gram826_run0 : Option (Grid 12) := box12112_24_gram826_run0Rows.map Grid.ofRows
private theorem box12112_24_gram826_run0_eq : (box12112_24_gram818_right.bind (run row12112Orientation.signs 8 0x9271b1607283b0634253513260322130)) = box12112_24_gram826_run0 := by decide +kernel

private theorem box12112_24_gram826_run : box12112_24_gram818_right.bind (run row12112Orientation.signs 8 0x9271b1607283b0634253513260322130) = box12112_24_gram826_run0 :=
  box12112_24_gram826_run0_eq

private def box12112_24_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram826_run0 0 0 3 6 (78370006716073) false).map Grid.toRows)
private def box12112_24_gram826_left : Option (Grid 12) := box12112_24_gram826_leftRows.map Grid.ofRows
private theorem box12112_24_gram826_left_eq : splitChild? row12112Orientation.signs box12112_24_gram826_run0 0 0 3 6 (78370006716073) false = box12112_24_gram826_left := by decide +kernel

private def box12112_24_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram826_run0 0 0 3 6 (78370006716073) true).map Grid.toRows)
private def box12112_24_gram826_right : Option (Grid 12) := box12112_24_gram826_rightRows.map Grid.ofRows
private theorem box12112_24_gram826_right_eq : splitChild? row12112Orientation.signs box12112_24_gram826_run0 0 0 3 6 (78370006716073) true = box12112_24_gram826_right := by decide +kernel

private def box12112_24_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram826_left.bind (run row12112Orientation.signs 3 0x756391626132))).map Grid.toRows)
private def box12112_24_gram827_run0 : Option (Grid 12) := box12112_24_gram827_run0Rows.map Grid.ofRows
private theorem box12112_24_gram827_run0_eq : (box12112_24_gram826_left.bind (run row12112Orientation.signs 3 0x756391626132)) = box12112_24_gram827_run0 := by decide +kernel

private theorem box12112_24_gram827_run : box12112_24_gram826_left.bind (run row12112Orientation.signs 3 0x756391626132) = box12112_24_gram827_run0 :=
  box12112_24_gram827_run0_eq

private def box12112_24_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram827_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram827_left : Option (Grid 12) := box12112_24_gram827_leftRows.map Grid.ofRows
private theorem box12112_24_gram827_left_eq : splitChild? row12112Orientation.signs box12112_24_gram827_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram827_left := by decide +kernel

private def box12112_24_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram827_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram827_right : Option (Grid 12) := box12112_24_gram827_rightRows.map Grid.ofRows
private theorem box12112_24_gram827_right_eq : splitChild? row12112Orientation.signs box12112_24_gram827_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram827_right := by decide +kernel

private def box12112_24_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram827_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b3724391752172857283b2639362))).map Grid.toRows)
private def box12112_24_gram828_run0 : Option (Grid 12) := box12112_24_gram828_run0Rows.map Grid.ofRows
private theorem box12112_24_gram828_run0_eq : (box12112_24_gram827_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b3724391752172857283b2639362)) = box12112_24_gram828_run0 := by decide +kernel

private theorem box12112_24_gram828_run : box12112_24_gram827_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b3724391752172857283b2639362) = box12112_24_gram828_run0 :=
  box12112_24_gram828_run0_eq

private def box12112_24_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram828_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram828_left : Option (Grid 12) := box12112_24_gram828_leftRows.map Grid.ofRows
private theorem box12112_24_gram828_left_eq : splitChild? row12112Orientation.signs box12112_24_gram828_run0 0 0 2 3 (71385907923566) false = box12112_24_gram828_left := by decide +kernel

private def box12112_24_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram828_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram828_right : Option (Grid 12) := box12112_24_gram828_rightRows.map Grid.ofRows
private theorem box12112_24_gram828_right_eq : splitChild? row12112Orientation.signs box12112_24_gram828_run0 0 0 2 3 (71385907923566) true = box12112_24_gram828_right := by decide +kernel

private def box12112_24_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram828_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172916265327132613251322130))).map Grid.toRows)
private def box12112_24_gram829_run0 : Option (Grid 12) := box12112_24_gram829_run0Rows.map Grid.ofRows
private theorem box12112_24_gram829_run0_eq : (box12112_24_gram828_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172916265327132613251322130)) = box12112_24_gram829_run0 := by decide +kernel

private theorem box12112_24_gram829_run : box12112_24_gram828_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172916265327132613251322130) = box12112_24_gram829_run0 :=
  box12112_24_gram829_run0_eq

def box12112_24_gram829 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172916265327132613251322130
private theorem box12112_24_gram829_checked : box12112_24_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram828_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram829_run (by decide +kernel)

private def box12112_24_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram828_right.bind (run row12112Orientation.signs 18 0xb1a4a152b432a2b143214210b1a5a1949183b563425353825182b3726532b13281322130))).map Grid.toRows)
private def box12112_24_gram830_run0 : Option (Grid 12) := box12112_24_gram830_run0Rows.map Grid.ofRows
private theorem box12112_24_gram830_run0_eq : (box12112_24_gram828_right.bind (run row12112Orientation.signs 18 0xb1a4a152b432a2b143214210b1a5a1949183b563425353825182b3726532b13281322130)) = box12112_24_gram830_run0 := by decide +kernel

private theorem box12112_24_gram830_run : box12112_24_gram828_right.bind (run row12112Orientation.signs 18 0xb1a4a152b432a2b143214210b1a5a1949183b563425353825182b3726532b13281322130) = box12112_24_gram830_run0 :=
  box12112_24_gram830_run0_eq

def box12112_24_gram830 : Tree 12 := .close 18 0xb1a4a152b432a2b143214210b1a5a1949183b563425353825182b3726532b13281322130
private theorem box12112_24_gram830_checked : box12112_24_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram830_run (by decide +kernel)

def box12112_24_gram828 : Tree 12 := .split 13 0xb263b372b263b3727285b263b3724391752172857283b2639362 2 3 (71385907923566) box12112_24_gram829 box12112_24_gram830
private theorem box12112_24_gram828_checked : box12112_24_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram828_run box12112_24_gram828_left_eq box12112_24_gram828_right_eq box12112_24_gram829_checked box12112_24_gram830_checked

private def box12112_24_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram827_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37243917285b2639362927175217285))).map Grid.toRows)
private def box12112_24_gram831_run0 : Option (Grid 12) := box12112_24_gram831_run0Rows.map Grid.ofRows
private theorem box12112_24_gram831_run0_eq : (box12112_24_gram827_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37243917285b2639362927175217285)) = box12112_24_gram831_run0 := by decide +kernel

private theorem box12112_24_gram831_run : box12112_24_gram827_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37243917285b2639362927175217285) = box12112_24_gram831_run0 :=
  box12112_24_gram831_run0_eq

private def box12112_24_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram831_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram831_left : Option (Grid 12) := box12112_24_gram831_leftRows.map Grid.ofRows
private theorem box12112_24_gram831_left_eq : splitChild? row12112Orientation.signs box12112_24_gram831_run0 0 0 2 3 (71385907923566) false = box12112_24_gram831_left := by decide +kernel

private def box12112_24_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram831_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram831_right : Option (Grid 12) := box12112_24_gram831_rightRows.map Grid.ofRows
private theorem box12112_24_gram831_right_eq : splitChild? row12112Orientation.signs box12112_24_gram831_run0 0 0 2 3 (71385907923566) true = box12112_24_gram831_right := by decide +kernel

private def box12112_24_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram831_left.bind (run row12112Orientation.signs 25 0xb1a4a194a982b172a152b4327132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b132613251322130))).map Grid.toRows)
private def box12112_24_gram832_run0 : Option (Grid 12) := box12112_24_gram832_run0Rows.map Grid.ofRows
private theorem box12112_24_gram832_run0_eq : (box12112_24_gram831_left.bind (run row12112Orientation.signs 25 0xb1a4a194a982b172a152b4327132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b132613251322130)) = box12112_24_gram832_run0 := by decide +kernel

private theorem box12112_24_gram832_run : box12112_24_gram831_left.bind (run row12112Orientation.signs 25 0xb1a4a194a982b172a152b4327132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b132613251322130) = box12112_24_gram832_run0 :=
  box12112_24_gram832_run0_eq

def box12112_24_gram832 : Tree 12 := .close 25 0xb1a4a194a982b172a152b4327132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b132613251322130
private theorem box12112_24_gram832_checked : box12112_24_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram831_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram832_run (by decide +kernel)

private def box12112_24_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram831_right.bind (run row12112Orientation.signs 32 0xb1a4a194a9649164b463a653b172a152a632b432a2b1645143514251a32154baa3b6b1a5b563b263b372b172a632b432a251a341432142107285a19472837183b2634253b37291628152653281326132513275212130))).map Grid.toRows)
private def box12112_24_gram833_run0 : Option (Grid 12) := box12112_24_gram833_run0Rows.map Grid.ofRows
private theorem box12112_24_gram833_run0_eq : (box12112_24_gram831_right.bind (run row12112Orientation.signs 32 0xb1a4a194a9649164b463a653b172a152a632b432a2b1645143514251a32154baa3b6b1a5b563b263b372b172a632b432a251a341432142107285a19472837183b2634253b37291628152653281326132513275212130)) = box12112_24_gram833_run0 := by decide +kernel

private def box12112_24_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram833_run0.bind (run row12112Orientation.signs 11 0xb1a4a194a9649164b463a653b172a152a632b432a2b1))).map Grid.toRows)
private def box12112_24_gram833_run32 : Option (Grid 12) := box12112_24_gram833_run32Rows.map Grid.ofRows
private theorem box12112_24_gram833_run32_eq : (box12112_24_gram833_run0.bind (run row12112Orientation.signs 11 0xb1a4a194a9649164b463a653b172a152a632b432a2b1)) = box12112_24_gram833_run32 := by decide +kernel

private theorem box12112_24_gram833_run : box12112_24_gram831_right.bind (run row12112Orientation.signs 43 0xb1a4a194a9649164b463a653b172a152a632b432a2b1645143514251a32154baa3b6b1a5b563b263b372b172a632b432a251a341432142107285a19472837183b2634253b37291628152653281326132513275212130) = box12112_24_gram833_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a194a9649164b463a653b172a152a632b432a2b1645143514251a32154baa3b6b1a5b563b263b372b172a632b432a251a341432142107285a19472837183b2634253b37291628152653281326132513275212130 box12112_24_gram833_run0_eq (box12112_24_gram833_run32_eq)

def box12112_24_gram833 : Tree 12 := .close 43 0xb1a4a194a9649164b463a653b172a152a632b432a2b1645143514251a32154baa3b6b1a5b563b263b372b172a632b432a251a341432142107285a19472837183b2634253b37291628152653281326132513275212130
private theorem box12112_24_gram833_checked : box12112_24_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram831_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram833_run (by decide +kernel)

def box12112_24_gram831 : Tree 12 := .split 13 0xb263b372b263b372b263b37243917285b2639362927175217285 2 3 (71385907923566) box12112_24_gram832 box12112_24_gram833
private theorem box12112_24_gram831_checked : box12112_24_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram827_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram831_run box12112_24_gram831_left_eq box12112_24_gram831_right_eq box12112_24_gram832_checked box12112_24_gram833_checked

def box12112_24_gram827 : Tree 12 := .split 3 0x756391626132 2 8 (-128860601135486) box12112_24_gram828 box12112_24_gram831
private theorem box12112_24_gram827_checked : box12112_24_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram826_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram827_run box12112_24_gram827_left_eq box12112_24_gram827_right_eq box12112_24_gram828_checked box12112_24_gram831_checked

private def box12112_24_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram826_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b372b3624031b263b3724391b263b3729362927172857563b2637263a251a1947683916265326132))).map Grid.toRows)
private def box12112_24_gram834_run0 : Option (Grid 12) := box12112_24_gram834_run0Rows.map Grid.ofRows
private theorem box12112_24_gram834_run0_eq : (box12112_24_gram826_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b372b3624031b263b3724391b263b3729362927172857563b2637263a251a1947683916265326132)) = box12112_24_gram834_run0 := by decide +kernel

private theorem box12112_24_gram834_run : box12112_24_gram826_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b372b3624031b263b3724391b263b3729362927172857563b2637263a251a1947683916265326132) = box12112_24_gram834_run0 :=
  box12112_24_gram834_run0_eq

private def box12112_24_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram834_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram834_left : Option (Grid 12) := box12112_24_gram834_leftRows.map Grid.ofRows
private theorem box12112_24_gram834_left_eq : splitChild? row12112Orientation.signs box12112_24_gram834_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram834_left := by decide +kernel

private def box12112_24_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram834_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram834_right : Option (Grid 12) := box12112_24_gram834_rightRows.map Grid.ofRows
private theorem box12112_24_gram834_right_eq : splitChild? row12112Orientation.signs box12112_24_gram834_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram834_right := by decide +kernel

private def box12112_24_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram834_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b16451425174214321421074ba54ba429674838453b432b13264514031a721432154ba4296b432645154bab563b263b372b172b362b4324391b263b37293629271728572837183b263b372b36281528132))).map Grid.toRows)
private def box12112_24_gram835_run0 : Option (Grid 12) := box12112_24_gram835_run0Rows.map Grid.ofRows
private theorem box12112_24_gram835_run0_eq : (box12112_24_gram834_left.bind (run row12112Orientation.signs 32 0x6194917474b2b43242b16451425174214321421074ba54ba429674838453b432b13264514031a721432154ba4296b432645154bab563b263b372b172b362b4324391b263b37293629271728572837183b263b372b36281528132)) = box12112_24_gram835_run0 := by decide +kernel

private def box12112_24_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram835_run0.bind (run row12112Orientation.signs 13 0x6194917474b2b43242b16451425174214321421074ba54ba4296))).map Grid.toRows)
private def box12112_24_gram835_run32 : Option (Grid 12) := box12112_24_gram835_run32Rows.map Grid.ofRows
private theorem box12112_24_gram835_run32_eq : (box12112_24_gram835_run0.bind (run row12112Orientation.signs 13 0x6194917474b2b43242b16451425174214321421074ba54ba4296)) = box12112_24_gram835_run32 := by decide +kernel

private theorem box12112_24_gram835_run : box12112_24_gram834_left.bind (run row12112Orientation.signs 45 0x6194917474b2b43242b16451425174214321421074ba54ba429674838453b432b13264514031a721432154ba4296b432645154bab563b263b372b172b362b4324391b263b37293629271728572837183b263b372b36281528132) = box12112_24_gram835_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x6194917474b2b43242b16451425174214321421074ba54ba429674838453b432b13264514031a721432154ba4296b432645154bab563b263b372b172b362b4324391b263b37293629271728572837183b263b372b36281528132 box12112_24_gram835_run0_eq (box12112_24_gram835_run32_eq)

def box12112_24_gram835 : Tree 12 := .close 45 0x6194917474b2b43242b16451425174214321421074ba54ba429674838453b432b13264514031a721432154ba4296b432645154bab563b263b372b172b362b4324391b263b37293629271728572837183b263b372b36281528132
private theorem box12112_24_gram835_checked : box12112_24_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram834_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram835_run (by decide +kernel)

private def box12112_24_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram834_right.bind (run row12112Orientation.signs 2 0xb3727285))).map Grid.toRows)
private def box12112_24_gram836_run0 : Option (Grid 12) := box12112_24_gram836_run0Rows.map Grid.ofRows
private theorem box12112_24_gram836_run0_eq : (box12112_24_gram834_right.bind (run row12112Orientation.signs 2 0xb3727285)) = box12112_24_gram836_run0 := by decide +kernel

private theorem box12112_24_gram836_run : box12112_24_gram834_right.bind (run row12112Orientation.signs 2 0xb3727285) = box12112_24_gram836_run0 :=
  box12112_24_gram836_run0_eq

private def box12112_24_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram836_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram836_left : Option (Grid 12) := box12112_24_gram836_leftRows.map Grid.ofRows
private theorem box12112_24_gram836_left_eq : splitChild? row12112Orientation.signs box12112_24_gram836_run0 0 0 2 3 (71385907923566) false = box12112_24_gram836_left := by decide +kernel

private def box12112_24_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram836_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram836_right : Option (Grid 12) := box12112_24_gram836_rightRows.map Grid.ofRows
private theorem box12112_24_gram836_right_eq : splitChild? row12112Orientation.signs box12112_24_gram836_run0 0 0 2 3 (71385907923566) true = box12112_24_gram836_right := by decide +kernel

private def box12112_24_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram836_left.bind (run row12112Orientation.signs 20 0xb172b142b4327132425154ba51bab1a5a1947283b563b372b36291626532b432b132513243212130))).map Grid.toRows)
private def box12112_24_gram837_run0 : Option (Grid 12) := box12112_24_gram837_run0Rows.map Grid.ofRows
private theorem box12112_24_gram837_run0_eq : (box12112_24_gram836_left.bind (run row12112Orientation.signs 20 0xb172b142b4327132425154ba51bab1a5a1947283b563b372b36291626532b432b132513243212130)) = box12112_24_gram837_run0 := by decide +kernel

private theorem box12112_24_gram837_run : box12112_24_gram836_left.bind (run row12112Orientation.signs 20 0xb172b142b4327132425154ba51bab1a5a1947283b563b372b36291626532b432b132513243212130) = box12112_24_gram837_run0 :=
  box12112_24_gram837_run0_eq

def box12112_24_gram837 : Tree 12 := .close 20 0xb172b142b4327132425154ba51bab1a5a1947283b563b372b36291626532b432b132513243212130
private theorem box12112_24_gram837_checked : box12112_24_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram836_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram837_run (by decide +kernel)

private def box12112_24_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram836_right.bind (run row12112Orientation.signs 27 0xb1a4a194a9549582b172a152b432a2b14321421054bab1a5a1947183b563b263b362916281526532b432b13281325132403143212130))).map Grid.toRows)
private def box12112_24_gram838_run0 : Option (Grid 12) := box12112_24_gram838_run0Rows.map Grid.ofRows
private theorem box12112_24_gram838_run0_eq : (box12112_24_gram836_right.bind (run row12112Orientation.signs 27 0xb1a4a194a9549582b172a152b432a2b14321421054bab1a5a1947183b563b263b362916281526532b432b13281325132403143212130)) = box12112_24_gram838_run0 := by decide +kernel

private theorem box12112_24_gram838_run : box12112_24_gram836_right.bind (run row12112Orientation.signs 27 0xb1a4a194a9549582b172a152b432a2b14321421054bab1a5a1947183b563b263b362916281526532b432b13281325132403143212130) = box12112_24_gram838_run0 :=
  box12112_24_gram838_run0_eq

def box12112_24_gram838 : Tree 12 := .close 27 0xb1a4a194a9549582b172a152b432a2b14321421054bab1a5a1947183b563b263b362916281526532b432b13281325132403143212130
private theorem box12112_24_gram838_checked : box12112_24_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram836_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram838_run (by decide +kernel)

def box12112_24_gram836 : Tree 12 := .split 2 0xb3727285 2 3 (71385907923566) box12112_24_gram837 box12112_24_gram838
private theorem box12112_24_gram836_checked : box12112_24_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram834_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram836_run box12112_24_gram836_left_eq box12112_24_gram836_right_eq box12112_24_gram837_checked box12112_24_gram838_checked

def box12112_24_gram834 : Tree 12 := .split 24 0xb263b3724210b263b372b3624031b263b3724391b263b3729362927172857563b2637263a251a1947683916265326132 2 8 (-128860601135486) box12112_24_gram835 box12112_24_gram836
private theorem box12112_24_gram834_checked : box12112_24_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram826_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram834_run box12112_24_gram834_left_eq box12112_24_gram834_right_eq box12112_24_gram835_checked box12112_24_gram836_checked

def box12112_24_gram826 : Tree 12 := .split 8 0x9271b1607283b0634253513260322130 3 6 (78370006716073) box12112_24_gram827 box12112_24_gram834
private theorem box12112_24_gram826_checked : box12112_24_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram818_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram826_run box12112_24_gram826_left_eq box12112_24_gram826_right_eq box12112_24_gram827_checked box12112_24_gram834_checked

def box12112_24_gram818 : Tree 12 := .split 0 0x0 2 3 (64986229860836) box12112_24_gram819 box12112_24_gram826
private theorem box12112_24_gram818_checked : box12112_24_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram810_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram818_run box12112_24_gram818_left_eq box12112_24_gram818_right_eq box12112_24_gram819_checked box12112_24_gram826_checked

def box12112_24_gram810 : Tree 12 := .split 4 0x7683516265326132 2 8 (-140224205541156) box12112_24_gram811 box12112_24_gram818
theorem box12112_24_gram810_checked : box12112_24_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram809_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram810_run box12112_24_gram810_left_eq box12112_24_gram810_right_eq box12112_24_gram811_checked box12112_24_gram818_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
