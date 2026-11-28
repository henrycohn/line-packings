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
private def box12112_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram166_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_13_gram194_run0 : Option (Grid 12) := box12112_13_gram194_run0Rows.map Grid.ofRows
private theorem box12112_13_gram194_run0_eq : (box12112_13_gram166_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_13_gram194_run0 := by decide +kernel

private theorem box12112_13_gram194_run : box12112_13_gram166_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_13_gram194_run0 :=
  box12112_13_gram194_run0_eq

private def box12112_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram194_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram194_left : Option (Grid 12) := box12112_13_gram194_leftRows.map Grid.ofRows
private theorem box12112_13_gram194_left_eq : splitChild? row12112Orientation.signs box12112_13_gram194_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram194_left := by decide +kernel

private def box12112_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram194_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram194_right : Option (Grid 12) := box12112_13_gram194_rightRows.map Grid.ofRows
private theorem box12112_13_gram194_right_eq : splitChild? row12112Orientation.signs box12112_13_gram194_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram194_right := by decide +kernel

private def box12112_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram194_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_13_gram195_run0 : Option (Grid 12) := box12112_13_gram195_run0Rows.map Grid.ofRows
private theorem box12112_13_gram195_run0_eq : (box12112_13_gram194_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_13_gram195_run0 := by decide +kernel

private theorem box12112_13_gram195_run : box12112_13_gram194_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_13_gram195_run0 :=
  box12112_13_gram195_run0_eq

private def box12112_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram195_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram195_left : Option (Grid 12) := box12112_13_gram195_leftRows.map Grid.ofRows
private theorem box12112_13_gram195_left_eq : splitChild? row12112Orientation.signs box12112_13_gram195_run0 0 0 2 3 (34875785829452) false = box12112_13_gram195_left := by decide +kernel

private def box12112_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram195_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram195_right : Option (Grid 12) := box12112_13_gram195_rightRows.map Grid.ofRows
private theorem box12112_13_gram195_right_eq : splitChild? row12112Orientation.signs box12112_13_gram195_run0 0 0 2 3 (34875785829452) true = box12112_13_gram195_right := by decide +kernel

private def box12112_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram195_left.bind (run row12112Orientation.signs 6 0x421086526532513250322130))).map Grid.toRows)
private def box12112_13_gram196_run0 : Option (Grid 12) := box12112_13_gram196_run0Rows.map Grid.ofRows
private theorem box12112_13_gram196_run0_eq : (box12112_13_gram195_left.bind (run row12112Orientation.signs 6 0x421086526532513250322130)) = box12112_13_gram196_run0 := by decide +kernel

private theorem box12112_13_gram196_run : box12112_13_gram195_left.bind (run row12112Orientation.signs 6 0x421086526532513250322130) = box12112_13_gram196_run0 :=
  box12112_13_gram196_run0_eq

private def box12112_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram196_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram196_left : Option (Grid 12) := box12112_13_gram196_leftRows.map Grid.ofRows
private theorem box12112_13_gram196_left_eq : splitChild? row12112Orientation.signs box12112_13_gram196_run0 0 0 3 6 (2716152159483) false = box12112_13_gram196_left := by decide +kernel

private def box12112_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram196_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram196_right : Option (Grid 12) := box12112_13_gram196_rightRows.map Grid.ofRows
private theorem box12112_13_gram196_right_eq : splitChild? row12112Orientation.signs box12112_13_gram196_run0 0 0 3 6 (2716152159483) true = box12112_13_gram196_right := by decide +kernel

private def box12112_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram196_left.bind (run row12112Orientation.signs 32 0x54bab4324031431043b24031b26343b2b372425154bab563b2637263b37276b3b2637263b37276b3b2637263b372a3b676b3b2637263b37276b3b263b372b263b372b263b3727283b2637263b376b16576835163863265326132))).map Grid.toRows)
private def box12112_13_gram197_run0 : Option (Grid 12) := box12112_13_gram197_run0Rows.map Grid.ofRows
private theorem box12112_13_gram197_run0_eq : (box12112_13_gram196_left.bind (run row12112Orientation.signs 32 0x54bab4324031431043b24031b26343b2b372425154bab563b2637263b37276b3b2637263b37276b3b2637263b372a3b676b3b2637263b37276b3b263b372b263b372b263b3727283b2637263b376b16576835163863265326132)) = box12112_13_gram197_run0 := by decide +kernel

private def box12112_13_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram197_run0.bind (run row12112Orientation.signs 13 0x54bab4324031431043b24031b26343b2b372425154bab563b263))).map Grid.toRows)
private def box12112_13_gram197_run32 : Option (Grid 12) := box12112_13_gram197_run32Rows.map Grid.ofRows
private theorem box12112_13_gram197_run32_eq : (box12112_13_gram197_run0.bind (run row12112Orientation.signs 13 0x54bab4324031431043b24031b26343b2b372425154bab563b263)) = box12112_13_gram197_run32 := by decide +kernel

private theorem box12112_13_gram197_run : box12112_13_gram196_left.bind (run row12112Orientation.signs 45 0x54bab4324031431043b24031b26343b2b372425154bab563b2637263b37276b3b2637263b37276b3b2637263b372a3b676b3b2637263b37276b3b263b372b263b372b263b3727283b2637263b376b16576835163863265326132) = box12112_13_gram197_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x54bab4324031431043b24031b26343b2b372425154bab563b2637263b37276b3b2637263b37276b3b2637263b372a3b676b3b2637263b37276b3b263b372b263b372b263b3727283b2637263b376b16576835163863265326132 box12112_13_gram197_run0_eq (box12112_13_gram197_run32_eq)

private def box12112_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram197_run32 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram197_left : Option (Grid 12) := box12112_13_gram197_leftRows.map Grid.ofRows
private theorem box12112_13_gram197_left_eq : splitChild? row12112Orientation.signs box12112_13_gram197_run32 0 0 2 8 (-148321177565175) false = box12112_13_gram197_left := by decide +kernel

private def box12112_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram197_run32 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram197_right : Option (Grid 12) := box12112_13_gram197_rightRows.map Grid.ofRows
private theorem box12112_13_gram197_right_eq : splitChild? row12112Orientation.signs box12112_13_gram197_run32 0 0 2 8 (-148321177565175) true = box12112_13_gram197_right := by decide +kernel

private def box12112_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram197_left.bind (run row12112Orientation.signs 22 0xa254a2b342b35463b2634263b372b4326432a341431054baa142b432423140314310a3b5728343b242514051))).map Grid.toRows)
private def box12112_13_gram198_run0 : Option (Grid 12) := box12112_13_gram198_run0Rows.map Grid.ofRows
private theorem box12112_13_gram198_run0_eq : (box12112_13_gram197_left.bind (run row12112Orientation.signs 22 0xa254a2b342b35463b2634263b372b4326432a341431054baa142b432423140314310a3b5728343b242514051)) = box12112_13_gram198_run0 := by decide +kernel

private theorem box12112_13_gram198_run : box12112_13_gram197_left.bind (run row12112Orientation.signs 22 0xa254a2b342b35463b2634263b372b4326432a341431054baa142b432423140314310a3b5728343b242514051) = box12112_13_gram198_run0 :=
  box12112_13_gram198_run0_eq

def box12112_13_gram198 : Tree 12 := .close 22 0xa254a2b342b35463b2634263b372b4326432a341431054baa142b432423140314310a3b5728343b242514051
private theorem box12112_13_gram198_checked : box12112_13_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram198_run (by decide +kernel)

private def box12112_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram197_right.bind (run row12112Orientation.signs 25 0xb1a4b45343b2b372a152b532b1325132431054baa2b8b3875386a8b57283b8738673b5635382b8328632b432425140514310))).map Grid.toRows)
private def box12112_13_gram199_run0 : Option (Grid 12) := box12112_13_gram199_run0Rows.map Grid.ofRows
private theorem box12112_13_gram199_run0_eq : (box12112_13_gram197_right.bind (run row12112Orientation.signs 25 0xb1a4b45343b2b372a152b532b1325132431054baa2b8b3875386a8b57283b8738673b5635382b8328632b432425140514310)) = box12112_13_gram199_run0 := by decide +kernel

private theorem box12112_13_gram199_run : box12112_13_gram197_right.bind (run row12112Orientation.signs 25 0xb1a4b45343b2b372a152b532b1325132431054baa2b8b3875386a8b57283b8738673b5635382b8328632b432425140514310) = box12112_13_gram199_run0 :=
  box12112_13_gram199_run0_eq

def box12112_13_gram199 : Tree 12 := .close 25 0xb1a4b45343b2b372a152b532b1325132431054baa2b8b3875386a8b57283b8738673b5635382b8328632b432425140514310
private theorem box12112_13_gram199_checked : box12112_13_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram199_run (by decide +kernel)

def box12112_13_gram197 : Tree 12 := .split 45 0x54bab4324031431043b24031b26343b2b372425154bab563b2637263b37276b3b2637263b37276b3b2637263b372a3b676b3b2637263b37276b3b263b372b263b372b263b3727283b2637263b376b16576835163863265326132 2 8 (-148321177565175) box12112_13_gram198 box12112_13_gram199
private theorem box12112_13_gram197_checked : box12112_13_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram197_run box12112_13_gram197_left_eq box12112_13_gram197_right_eq box12112_13_gram198_checked box12112_13_gram199_checked

private def box12112_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram196_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b543b2b832b432425154baa3b6b873b563b263b372b263b163b372b263b372728372637683b2635163865265326132))).map Grid.toRows)
private def box12112_13_gram200_run0 : Option (Grid 12) := box12112_13_gram200_run0Rows.map Grid.ofRows
private theorem box12112_13_gram200_run0_eq : (box12112_13_gram196_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b543b2b832b432425154baa3b6b873b563b263b372b263b163b372b263b372728372637683b2635163865265326132)) = box12112_13_gram200_run0 := by decide +kernel

private def box12112_13_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram200_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341))).map Grid.toRows)
private def box12112_13_gram200_run32 : Option (Grid 12) := box12112_13_gram200_run32Rows.map Grid.ofRows
private theorem box12112_13_gram200_run32_eq : (box12112_13_gram200_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341)) = box12112_13_gram200_run32 := by decide +kernel

private theorem box12112_13_gram200_run : box12112_13_gram196_right.bind (run row12112Orientation.signs 37 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b543b2b832b432425154baa3b6b873b563b263b372b263b163b372b263b372728372637683b2635163865265326132) = box12112_13_gram200_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b543b2b832b432425154baa3b6b873b563b263b372b263b163b372b263b372728372637683b2635163865265326132 box12112_13_gram200_run0_eq (box12112_13_gram200_run32_eq)

def box12112_13_gram200 : Tree 12 := .close 37 0xb1a4b432b132a132a341431043b2a1524251403154baa2b8a8b5a3b543b2b832b432425154baa3b6b873b563b263b372b263b163b372b263b372728372637683b2635163865265326132
private theorem box12112_13_gram200_checked : box12112_13_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram196_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram200_run (by decide +kernel)

def box12112_13_gram196 : Tree 12 := .split 6 0x421086526532513250322130 3 6 (2716152159483) box12112_13_gram197 box12112_13_gram200
private theorem box12112_13_gram196_checked : box12112_13_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram196_run box12112_13_gram196_left_eq box12112_13_gram196_right_eq box12112_13_gram197_checked box12112_13_gram200_checked

private def box12112_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram195_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130))).map Grid.toRows)
private def box12112_13_gram201_run0 : Option (Grid 12) := box12112_13_gram201_run0Rows.map Grid.ofRows
private theorem box12112_13_gram201_run0_eq : (box12112_13_gram195_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130)) = box12112_13_gram201_run0 := by decide +kernel

private theorem box12112_13_gram201_run : box12112_13_gram195_right.bind (run row12112Orientation.signs 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130) = box12112_13_gram201_run0 :=
  box12112_13_gram201_run0_eq

private def box12112_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram201_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram201_left : Option (Grid 12) := box12112_13_gram201_leftRows.map Grid.ofRows
private theorem box12112_13_gram201_left_eq : splitChild? row12112Orientation.signs box12112_13_gram201_run0 0 0 3 6 (2716152159483) false = box12112_13_gram201_left := by decide +kernel

private def box12112_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram201_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram201_right : Option (Grid 12) := box12112_13_gram201_rightRows.map Grid.ofRows
private theorem box12112_13_gram201_right_eq : splitChild? row12112Orientation.signs box12112_13_gram201_run0 0 0 3 6 (2716152159483) true = box12112_13_gram201_right := by decide +kernel

private def box12112_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram201_left.bind (run row12112Orientation.signs 5 0xb2639362653260329271))).map Grid.toRows)
private def box12112_13_gram202_run0 : Option (Grid 12) := box12112_13_gram202_run0Rows.map Grid.ofRows
private theorem box12112_13_gram202_run0_eq : (box12112_13_gram201_left.bind (run row12112Orientation.signs 5 0xb2639362653260329271)) = box12112_13_gram202_run0 := by decide +kernel

private theorem box12112_13_gram202_run : box12112_13_gram201_left.bind (run row12112Orientation.signs 5 0xb2639362653260329271) = box12112_13_gram202_run0 :=
  box12112_13_gram202_run0_eq

private def box12112_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram202_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram202_left : Option (Grid 12) := box12112_13_gram202_leftRows.map Grid.ofRows
private theorem box12112_13_gram202_left_eq : splitChild? row12112Orientation.signs box12112_13_gram202_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram202_left := by decide +kernel

private def box12112_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram202_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram202_right : Option (Grid 12) := box12112_13_gram202_rightRows.map Grid.ofRows
private theorem box12112_13_gram202_right_eq : splitChild? row12112Orientation.signs box12112_13_gram202_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram202_right := by decide +kernel

private def box12112_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram202_left.bind (run row12112Orientation.signs 32 0x61b7b1a576b37683b563b372a152a2b1b32186909086b1a5b563b263b372b172906292867285b263b37290718690b263b37275327132703290717285b2639062753271327032b387a19472839183b863805286328132))).map Grid.toRows)
private def box12112_13_gram203_run0 : Option (Grid 12) := box12112_13_gram203_run0Rows.map Grid.ofRows
private theorem box12112_13_gram203_run0_eq : (box12112_13_gram202_left.bind (run row12112Orientation.signs 32 0x61b7b1a576b37683b563b372a152a2b1b32186909086b1a5b563b263b372b172906292867285b263b37290718690b263b37275327132703290717285b2639062753271327032b387a19472839183b863805286328132)) = box12112_13_gram203_run0 := by decide +kernel

private def box12112_13_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram203_run0.bind (run row12112Orientation.signs 11 0x61b7b1a576b37683b563b372a152a2b1b32186909086))).map Grid.toRows)
private def box12112_13_gram203_run32 : Option (Grid 12) := box12112_13_gram203_run32Rows.map Grid.ofRows
private theorem box12112_13_gram203_run32_eq : (box12112_13_gram203_run0.bind (run row12112Orientation.signs 11 0x61b7b1a576b37683b563b372a152a2b1b32186909086)) = box12112_13_gram203_run32 := by decide +kernel

private theorem box12112_13_gram203_run : box12112_13_gram202_left.bind (run row12112Orientation.signs 43 0x61b7b1a576b37683b563b372a152a2b1b32186909086b1a5b563b263b372b172906292867285b263b37290718690b263b37275327132703290717285b2639062753271327032b387a19472839183b863805286328132) = box12112_13_gram203_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x61b7b1a576b37683b563b372a152a2b1b32186909086b1a5b563b263b372b172906292867285b263b37290718690b263b37275327132703290717285b2639062753271327032b387a19472839183b863805286328132 box12112_13_gram203_run0_eq (box12112_13_gram203_run32_eq)

def box12112_13_gram203 : Tree 12 := .close 43 0x61b7b1a576b37683b563b372a152a2b1b32186909086b1a5b563b263b372b172906292867285b263b37290718690b263b37275327132703290717285b2639062753271327032b387a19472839183b863805286328132
private theorem box12112_13_gram203_checked : box12112_13_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram203_run (by decide +kernel)

private def box12112_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram202_right.bind (run row12112Orientation.signs 17 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b372b263b372a194728391838132))).map Grid.toRows)
private def box12112_13_gram204_run0 : Option (Grid 12) := box12112_13_gram204_run0Rows.map Grid.ofRows
private theorem box12112_13_gram204_run0_eq : (box12112_13_gram202_right.bind (run row12112Orientation.signs 17 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b372b263b372a194728391838132)) = box12112_13_gram204_run0 := by decide +kernel

private theorem box12112_13_gram204_run : box12112_13_gram202_right.bind (run row12112Orientation.signs 17 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b372b263b372a194728391838132) = box12112_13_gram204_run0 :=
  box12112_13_gram204_run0_eq

def box12112_13_gram204 : Tree 12 := .close 17 0xb1a5a152b132a2b1b1a5b563b263b372b172b263b372b263b372a194728391838132
private theorem box12112_13_gram204_checked : box12112_13_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram204_run (by decide +kernel)

def box12112_13_gram202 : Tree 12 := .split 5 0xb2639362653260329271 2 8 (-148321177565175) box12112_13_gram203 box12112_13_gram204
private theorem box12112_13_gram202_checked : box12112_13_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram202_run box12112_13_gram202_left_eq box12112_13_gram202_right_eq box12112_13_gram203_checked box12112_13_gram204_checked

private def box12112_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram201_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_13_gram205_run0 : Option (Grid 12) := box12112_13_gram205_run0Rows.map Grid.ofRows
private theorem box12112_13_gram205_run0_eq : (box12112_13_gram201_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_13_gram205_run0 := by decide +kernel

private theorem box12112_13_gram205_run : box12112_13_gram201_right.bind (run row12112Orientation.signs 15 0xb372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_13_gram205_run0 :=
  box12112_13_gram205_run0_eq

private def box12112_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram205_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram205_left : Option (Grid 12) := box12112_13_gram205_leftRows.map Grid.ofRows
private theorem box12112_13_gram205_left_eq : splitChild? row12112Orientation.signs box12112_13_gram205_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram205_left := by decide +kernel

private def box12112_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram205_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram205_right : Option (Grid 12) := box12112_13_gram205_rightRows.map Grid.ofRows
private theorem box12112_13_gram205_right_eq : splitChild? row12112Orientation.signs box12112_13_gram205_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram205_right := by decide +kernel

private def box12112_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram205_left.bind (run row12112Orientation.signs 10 0xa052a2b1a05151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_13_gram206_run0 : Option (Grid 12) := box12112_13_gram206_run0Rows.map Grid.ofRows
private theorem box12112_13_gram206_run0_eq : (box12112_13_gram205_left.bind (run row12112Orientation.signs 10 0xa052a2b1a05151bab1a5a1949183b563b1328132)) = box12112_13_gram206_run0 := by decide +kernel

private theorem box12112_13_gram206_run : box12112_13_gram205_left.bind (run row12112Orientation.signs 10 0xa052a2b1a05151bab1a5a1949183b563b1328132) = box12112_13_gram206_run0 :=
  box12112_13_gram206_run0_eq

def box12112_13_gram206 : Tree 12 := .close 10 0xa052a2b1a05151bab1a5a1949183b563b1328132
private theorem box12112_13_gram206_checked : box12112_13_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram206_run (by decide +kernel)

private def box12112_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram205_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372a1527132a2b1b1a5a19472839183b563b1328132))).map Grid.toRows)
private def box12112_13_gram207_run0 : Option (Grid 12) := box12112_13_gram207_run0Rows.map Grid.ofRows
private theorem box12112_13_gram207_run0_eq : (box12112_13_gram205_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372a1527132a2b1b1a5a19472839183b563b1328132)) = box12112_13_gram207_run0 := by decide +kernel

private theorem box12112_13_gram207_run : box12112_13_gram205_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372a1527132a2b1b1a5a19472839183b563b1328132) = box12112_13_gram207_run0 :=
  box12112_13_gram207_run0_eq

def box12112_13_gram207 : Tree 12 := .close 15 0x21b7b1a5b563b263b372a1527132a2b1b1a5a19472839183b563b1328132
private theorem box12112_13_gram207_checked : box12112_13_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram207_run (by decide +kernel)

def box12112_13_gram205 : Tree 12 := .split 15 0xb372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-148321177565175) box12112_13_gram206 box12112_13_gram207
private theorem box12112_13_gram205_checked : box12112_13_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram205_run box12112_13_gram205_left_eq box12112_13_gram205_right_eq box12112_13_gram206_checked box12112_13_gram207_checked

def box12112_13_gram201 : Tree 12 := .split 18 0x728575327285753272857532728550327521728372635063b16286526132513260322130 3 6 (2716152159483) box12112_13_gram202 box12112_13_gram205
private theorem box12112_13_gram201_checked : box12112_13_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram201_run box12112_13_gram201_left_eq box12112_13_gram201_right_eq box12112_13_gram202_checked box12112_13_gram205_checked

def box12112_13_gram195 : Tree 12 := .split 1 0xa285 2 3 (34875785829452) box12112_13_gram196 box12112_13_gram201
private theorem box12112_13_gram195_checked : box12112_13_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram194_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram195_run box12112_13_gram195_left_eq box12112_13_gram195_right_eq box12112_13_gram196_checked box12112_13_gram201_checked

private def box12112_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram194_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873b263b372b832b3875386b2637263b8326532b387538676b3b873b3727263b83276b3b263b372b263b3726532b173b2635386b376768372837263863276838652))).map Grid.toRows)
private def box12112_13_gram208_run0 : Option (Grid 12) := box12112_13_gram208_run0Rows.map Grid.ofRows
private theorem box12112_13_gram208_run0_eq : (box12112_13_gram194_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873b263b372b832b3875386b2637263b8326532b387538676b3b873b3727263b83276b3b263b372b263b3726532b173b2635386b376768372837263863276838652)) = box12112_13_gram208_run0 := by decide +kernel

private def box12112_13_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram208_run0.bind (run row12112Orientation.signs 20 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873))).map Grid.toRows)
private def box12112_13_gram208_run32 : Option (Grid 12) := box12112_13_gram208_run32Rows.map Grid.ofRows
private theorem box12112_13_gram208_run32_eq : (box12112_13_gram208_run0.bind (run row12112Orientation.signs 20 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873)) = box12112_13_gram208_run32 := by decide +kernel

private theorem box12112_13_gram208_run : box12112_13_gram194_right.bind (run row12112Orientation.signs 52 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873b263b372b832b3875386b2637263b8326532b387538676b3b873b3727263b83276b3b263b372b263b3726532b173b2635386b376768372837263863276838652) = box12112_13_gram208_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873b263b372b832b3875386b2637263b8326532b387538676b3b873b3727263b83276b3b263b372b263b3726532b173b2635386b376768372837263863276838652 box12112_13_gram208_run0_eq (box12112_13_gram208_run32_eq)

private def box12112_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram208_run32 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram208_left : Option (Grid 12) := box12112_13_gram208_leftRows.map Grid.ofRows
private theorem box12112_13_gram208_left_eq : splitChild? row12112Orientation.signs box12112_13_gram208_run32 0 0 2 3 (34875785829452) false = box12112_13_gram208_left := by decide +kernel

private def box12112_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram208_run32 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram208_right : Option (Grid 12) := box12112_13_gram208_rightRows.map Grid.ofRows
private theorem box12112_13_gram208_right_eq : splitChild? row12112Orientation.signs box12112_13_gram208_run32 0 0 2 3 (34875785829452) true = box12112_13_gram208_right := by decide +kernel

private def box12112_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram208_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163a1526532b1325132a2b8b3875386b2635163b372b8328632653261322130))).map Grid.toRows)
private def box12112_13_gram209_run0 : Option (Grid 12) := box12112_13_gram209_run0Rows.map Grid.ofRows
private theorem box12112_13_gram209_run0_eq : (box12112_13_gram208_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163a1526532b1325132a2b8b3875386b2635163b372b8328632653261322130)) = box12112_13_gram209_run0 := by decide +kernel

private theorem box12112_13_gram209_run : box12112_13_gram208_left.bind (run row12112Orientation.signs 19 0x51bab1a5b5635163a1526532b1325132a2b8b3875386b2635163b372b8328632653261322130) = box12112_13_gram209_run0 :=
  box12112_13_gram209_run0_eq

def box12112_13_gram209 : Tree 12 := .close 19 0x51bab1a5b5635163a1526532b1325132a2b8b3875386b2635163b372b8328632653261322130
private theorem box12112_13_gram209_checked : box12112_13_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram209_run (by decide +kernel)

private def box12112_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram208_right.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a1526532b13251322130))).map Grid.toRows)
private def box12112_13_gram210_run0 : Option (Grid 12) := box12112_13_gram210_run0Rows.map Grid.ofRows
private theorem box12112_13_gram210_run0_eq : (box12112_13_gram208_right.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a1526532b13251322130)) = box12112_13_gram210_run0 := by decide +kernel

private theorem box12112_13_gram210_run : box12112_13_gram208_right.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a1526532b13251322130) = box12112_13_gram210_run0 :=
  box12112_13_gram210_run0_eq

def box12112_13_gram210 : Tree 12 := .close 9 0x51bab1a5b563b372a1526532b13251322130
private theorem box12112_13_gram210_checked : box12112_13_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram210_run (by decide +kernel)

def box12112_13_gram208 : Tree 12 := .split 52 0xa2b8b387a8b5b873b563b2637263b832b38776b3b873b263b832b387b873b263b832b387a285b873b263b372b832b3875386b2637263b8326532b387538676b3b873b3727263b83276b3b263b372b263b3726532b173b2635386b376768372837263863276838652 2 3 (34875785829452) box12112_13_gram209 box12112_13_gram210
private theorem box12112_13_gram208_checked : box12112_13_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram194_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram208_run box12112_13_gram208_left_eq box12112_13_gram208_right_eq box12112_13_gram209_checked box12112_13_gram210_checked

def box12112_13_gram194 : Tree 12 := .split 4 0x5163516265326132 2 8 (-136710626180801) box12112_13_gram195 box12112_13_gram208
theorem box12112_13_gram194_checked : box12112_13_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram194_run box12112_13_gram194_left_eq box12112_13_gram194_right_eq box12112_13_gram195_checked box12112_13_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
