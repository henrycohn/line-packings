module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram288_run : box12112_4_gram270_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram270_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram270_right

private def box12112_4_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram270_right 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram288_left : Option (Grid 12) := box12112_4_gram288_leftRows.map Grid.ofRows
private theorem box12112_4_gram288_left_eq : splitChild? row12112Orientation.signs box12112_4_gram270_right 0 0 2 3 (46583895623567) false = box12112_4_gram288_left := by decide +kernel

private def box12112_4_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram270_right 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram288_right : Option (Grid 12) := box12112_4_gram288_rightRows.map Grid.ofRows
private theorem box12112_4_gram288_right_eq : splitChild? row12112Orientation.signs box12112_4_gram270_right 0 0 2 3 (46583895623567) true = box12112_4_gram288_right := by decide +kernel

private def box12112_4_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram288_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_4_gram289_run0 : Option (Grid 12) := box12112_4_gram289_run0Rows.map Grid.ofRows
private theorem box12112_4_gram289_run0_eq : (box12112_4_gram288_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_4_gram289_run0 := by decide +kernel

private theorem box12112_4_gram289_run : box12112_4_gram288_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_4_gram289_run0 :=
  box12112_4_gram289_run0_eq

private def box12112_4_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram289_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram289_left : Option (Grid 12) := box12112_4_gram289_leftRows.map Grid.ofRows
private theorem box12112_4_gram289_left_eq : splitChild? row12112Orientation.signs box12112_4_gram289_run0 0 0 3 6 (35262457621391) false = box12112_4_gram289_left := by decide +kernel

private def box12112_4_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram289_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram289_right : Option (Grid 12) := box12112_4_gram289_rightRows.map Grid.ofRows
private theorem box12112_4_gram289_right_eq : splitChild? row12112Orientation.signs box12112_4_gram289_run0 0 0 3 6 (35262457621391) true = box12112_4_gram289_right := by decide +kernel

private def box12112_4_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram289_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_4_gram290_run0 : Option (Grid 12) := box12112_4_gram290_run0Rows.map Grid.ofRows
private theorem box12112_4_gram290_run0_eq : (box12112_4_gram289_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_4_gram290_run0 := by decide +kernel

private theorem box12112_4_gram290_run : box12112_4_gram289_left.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_4_gram290_run0 :=
  box12112_4_gram290_run0_eq

private def box12112_4_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram290_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram290_left : Option (Grid 12) := box12112_4_gram290_leftRows.map Grid.ofRows
private theorem box12112_4_gram290_left_eq : splitChild? row12112Orientation.signs box12112_4_gram290_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram290_left := by decide +kernel

private def box12112_4_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram290_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram290_right : Option (Grid 12) := box12112_4_gram290_rightRows.map Grid.ofRows
private theorem box12112_4_gram290_right_eq : splitChild? row12112Orientation.signs box12112_4_gram290_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram290_right := by decide +kernel

private def box12112_4_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram290_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_4_gram291_run0 : Option (Grid 12) := box12112_4_gram291_run0Rows.map Grid.ofRows
private theorem box12112_4_gram291_run0_eq : (box12112_4_gram290_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_4_gram291_run0 := by decide +kernel

private theorem box12112_4_gram291_run : box12112_4_gram290_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_4_gram291_run0 :=
  box12112_4_gram291_run0_eq

private def box12112_4_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram291_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram291_left : Option (Grid 12) := box12112_4_gram291_leftRows.map Grid.ofRows
private theorem box12112_4_gram291_left_eq : splitChild? row12112Orientation.signs box12112_4_gram291_run0 0 0 2 3 (31168712773726) false = box12112_4_gram291_left := by decide +kernel

private def box12112_4_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram291_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram291_right : Option (Grid 12) := box12112_4_gram291_rightRows.map Grid.ofRows
private theorem box12112_4_gram291_right_eq : splitChild? row12112Orientation.signs box12112_4_gram291_run0 0 0 2 3 (31168712773726) true = box12112_4_gram291_right := by decide +kernel

private def box12112_4_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram291_left.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b132a2b8a8b5b873b563b263b372b832653281325386b2638163b3728632b1657283516386526532613251322130))).map Grid.toRows)
private def box12112_4_gram292_run0 : Option (Grid 12) := box12112_4_gram292_run0Rows.map Grid.ofRows
private theorem box12112_4_gram292_run0_eq : (box12112_4_gram291_left.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b132a2b8a8b5b873b563b263b372b832653281325386b2638163b3728632b1657283516386526532613251322130)) = box12112_4_gram292_run0 := by decide +kernel

private theorem box12112_4_gram292_run : box12112_4_gram291_left.bind (run row12112Orientation.signs 27 0x51baa1b8b1a5a152b132a2b8a8b5b873b563b263b372b832653281325386b2638163b3728632b1657283516386526532613251322130) = box12112_4_gram292_run0 :=
  box12112_4_gram292_run0_eq

def box12112_4_gram292 : Tree 12 := .close 27 0x51baa1b8b1a5a152b132a2b8a8b5b873b563b263b372b832653281325386b2638163b3728632b1657283516386526532613251322130
private theorem box12112_4_gram292_checked : box12112_4_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram292_run (by decide +kernel)

private def box12112_4_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram291_right.bind (run row12112Orientation.signs 22 0x728576b3b263b37275327285b263b37275327285b263b372753272857532728575217283b162813251322130))).map Grid.toRows)
private def box12112_4_gram293_run0 : Option (Grid 12) := box12112_4_gram293_run0Rows.map Grid.ofRows
private theorem box12112_4_gram293_run0_eq : (box12112_4_gram291_right.bind (run row12112Orientation.signs 22 0x728576b3b263b37275327285b263b37275327285b263b372753272857532728575217283b162813251322130)) = box12112_4_gram293_run0 := by decide +kernel

private theorem box12112_4_gram293_run : box12112_4_gram291_right.bind (run row12112Orientation.signs 22 0x728576b3b263b37275327285b263b37275327285b263b372753272857532728575217283b162813251322130) = box12112_4_gram293_run0 :=
  box12112_4_gram293_run0_eq

private def box12112_4_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram293_run0 0 0 3 6 (23158956529644) false).map Grid.toRows)
private def box12112_4_gram293_left : Option (Grid 12) := box12112_4_gram293_leftRows.map Grid.ofRows
private theorem box12112_4_gram293_left_eq : splitChild? row12112Orientation.signs box12112_4_gram293_run0 0 0 3 6 (23158956529644) false = box12112_4_gram293_left := by decide +kernel

private def box12112_4_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram293_run0 0 0 3 6 (23158956529644) true).map Grid.toRows)
private def box12112_4_gram293_right : Option (Grid 12) := box12112_4_gram293_rightRows.map Grid.ofRows
private theorem box12112_4_gram293_right_eq : splitChild? row12112Orientation.signs box12112_4_gram293_run0 0 0 3 6 (23158956529644) true = box12112_4_gram293_right := by decide +kernel

private def box12112_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram293_left.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a1949183b563b3729362b1329271))).map Grid.toRows)
private def box12112_4_gram294_run0 : Option (Grid 12) := box12112_4_gram294_run0Rows.map Grid.ofRows
private theorem box12112_4_gram294_run0_eq : (box12112_4_gram293_left.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a1949183b563b3729362b1329271)) = box12112_4_gram294_run0 := by decide +kernel

private theorem box12112_4_gram294_run : box12112_4_gram293_left.bind (run row12112Orientation.signs 12 0xb1a5a152b132a2b1b1a5a1949183b563b3729362b1329271) = box12112_4_gram294_run0 :=
  box12112_4_gram294_run0_eq

def box12112_4_gram294 : Tree 12 := .close 12 0xb1a5a152b132a2b1b1a5a1949183b563b3729362b1329271
private theorem box12112_4_gram294_checked : box12112_4_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram294_run (by decide +kernel)

private def box12112_4_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram293_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3729172a152b132a2b1b1a57285a194b5637563b263b37291726532b1327132))).map Grid.toRows)
private def box12112_4_gram295_run0 : Option (Grid 12) := box12112_4_gram295_run0Rows.map Grid.ofRows
private theorem box12112_4_gram295_run0_eq : (box12112_4_gram293_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3729172a152b132a2b1b1a57285a194b5637563b263b37291726532b1327132)) = box12112_4_gram295_run0 := by decide +kernel

private theorem box12112_4_gram295_run : box12112_4_gram293_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3729172a152b132a2b1b1a57285a194b5637563b263b37291726532b1327132) = box12112_4_gram295_run0 :=
  box12112_4_gram295_run0_eq

def box12112_4_gram295 : Tree 12 := .close 19 0xb1a5a194b563b3729172a152b132a2b1b1a57285a194b5637563b263b37291726532b1327132
private theorem box12112_4_gram295_checked : box12112_4_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram295_run (by decide +kernel)

def box12112_4_gram293 : Tree 12 := .split 22 0x728576b3b263b37275327285b263b37275327285b263b372753272857532728575217283b162813251322130 3 6 (23158956529644) box12112_4_gram294 box12112_4_gram295
private theorem box12112_4_gram293_checked : box12112_4_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram293_run box12112_4_gram293_left_eq box12112_4_gram293_right_eq box12112_4_gram294_checked box12112_4_gram295_checked

def box12112_4_gram291 : Tree 12 := .split 1 0x7285 2 3 (31168712773726) box12112_4_gram292 box12112_4_gram293
private theorem box12112_4_gram291_checked : box12112_4_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram291_run box12112_4_gram291_left_eq box12112_4_gram291_right_eq box12112_4_gram292_checked box12112_4_gram293_checked

private def box12112_4_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram290_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b832b1325132b387a1875386a8b5a7b5b873b5637563b263b83275326532b387538676b3b873b387b873b173b863b263b372813272838163863272858652))).map Grid.toRows)
private def box12112_4_gram296_run0 : Option (Grid 12) := box12112_4_gram296_run0Rows.map Grid.ofRows
private theorem box12112_4_gram296_run0_eq : (box12112_4_gram290_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b832b1325132b387a1875386a8b5a7b5b873b5637563b263b83275326532b387538676b3b873b387b873b173b863b263b372813272838163863272858652)) = box12112_4_gram296_run0 := by decide +kernel

private def box12112_4_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram296_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873))).map Grid.toRows)
private def box12112_4_gram296_run32 : Option (Grid 12) := box12112_4_gram296_run32Rows.map Grid.ofRows
private theorem box12112_4_gram296_run32_eq : (box12112_4_gram296_run0.bind (run row12112Orientation.signs 4 0x51baa1b8b1a5b873)) = box12112_4_gram296_run32 := by decide +kernel

private theorem box12112_4_gram296_run : box12112_4_gram290_right.bind (run row12112Orientation.signs 36 0x51baa1b8b1a5b873b563b832b1325132b387a1875386a8b5a7b5b873b5637563b263b83275326532b387538676b3b873b387b873b173b863b263b372813272838163863272858652) = box12112_4_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8b1a5b873b563b832b1325132b387a1875386a8b5a7b5b873b5637563b263b83275326532b387538676b3b873b387b873b173b863b263b372813272838163863272858652 box12112_4_gram296_run0_eq (box12112_4_gram296_run32_eq)

def box12112_4_gram296 : Tree 12 := .close 36 0x51baa1b8b1a5b873b563b832b1325132b387a1875386a8b5a7b5b873b5637563b263b83275326532b387538676b3b873b387b873b173b863b263b372813272838163863272858652
private theorem box12112_4_gram296_checked : box12112_4_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram296_run (by decide +kernel)

def box12112_4_gram290 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-133852244287611) box12112_4_gram291 box12112_4_gram296
private theorem box12112_4_gram290_checked : box12112_4_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram290_run box12112_4_gram290_left_eq box12112_4_gram290_right_eq box12112_4_gram291_checked box12112_4_gram296_checked

private def box12112_4_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram289_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132))).map Grid.toRows)
private def box12112_4_gram297_run0 : Option (Grid 12) := box12112_4_gram297_run0Rows.map Grid.ofRows
private theorem box12112_4_gram297_run0_eq : (box12112_4_gram289_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132)) = box12112_4_gram297_run0 := by decide +kernel

private theorem box12112_4_gram297_run : box12112_4_gram289_right.bind (run row12112Orientation.signs 9 0x7285b16575637683b5635163516265326132) = box12112_4_gram297_run0 :=
  box12112_4_gram297_run0_eq

private def box12112_4_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram297_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram297_left : Option (Grid 12) := box12112_4_gram297_leftRows.map Grid.ofRows
private theorem box12112_4_gram297_left_eq : splitChild? row12112Orientation.signs box12112_4_gram297_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram297_left := by decide +kernel

private def box12112_4_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram297_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram297_right : Option (Grid 12) := box12112_4_gram297_rightRows.map Grid.ofRows
private theorem box12112_4_gram297_right_eq : splitChild? row12112Orientation.signs box12112_4_gram297_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram297_right := by decide +kernel

private def box12112_4_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram297_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272857283b263))).map Grid.toRows)
private def box12112_4_gram298_run0 : Option (Grid 12) := box12112_4_gram298_run0Rows.map Grid.ofRows
private theorem box12112_4_gram298_run0_eq : (box12112_4_gram297_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272857283b263)) = box12112_4_gram298_run0 := by decide +kernel

private theorem box12112_4_gram298_run : box12112_4_gram297_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272857283b263) = box12112_4_gram298_run0 :=
  box12112_4_gram298_run0_eq

private def box12112_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram298_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram298_left : Option (Grid 12) := box12112_4_gram298_leftRows.map Grid.ofRows
private theorem box12112_4_gram298_left_eq : splitChild? row12112Orientation.signs box12112_4_gram298_run0 0 0 2 3 (31168712773726) false = box12112_4_gram298_left := by decide +kernel

private def box12112_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram298_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram298_right : Option (Grid 12) := box12112_4_gram298_rightRows.map Grid.ofRows
private theorem box12112_4_gram298_right_eq : splitChild? row12112Orientation.signs box12112_4_gram298_run0 0 0 2 3 (31168712773726) true = box12112_4_gram298_right := by decide +kernel

private def box12112_4_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram298_left.bind (run row12112Orientation.signs 32 0x51baa1b881a6b1a5a86586b3b8738163b372b362a152b832a6328632b532b132a3b8a2b872b8a3b6a8b582b3b8738673b563b263b372b362b83276327283b2635163b372b3626532613251322130))).map Grid.toRows)
private def box12112_4_gram299_run0 : Option (Grid 12) := box12112_4_gram299_run0Rows.map Grid.ofRows
private theorem box12112_4_gram299_run0_eq : (box12112_4_gram298_left.bind (run row12112Orientation.signs 32 0x51baa1b881a6b1a5a86586b3b8738163b372b362a152b832a6328632b532b132a3b8a2b872b8a3b6a8b582b3b8738673b563b263b372b362b83276327283b2635163b372b3626532613251322130)) = box12112_4_gram299_run0 := by decide +kernel

private def box12112_4_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram299_run0.bind (run row12112Orientation.signs 7 0x51baa1b881a6b1a5a86586b3b873))).map Grid.toRows)
private def box12112_4_gram299_run32 : Option (Grid 12) := box12112_4_gram299_run32Rows.map Grid.ofRows
private theorem box12112_4_gram299_run32_eq : (box12112_4_gram299_run0.bind (run row12112Orientation.signs 7 0x51baa1b881a6b1a5a86586b3b873)) = box12112_4_gram299_run32 := by decide +kernel

private theorem box12112_4_gram299_run : box12112_4_gram298_left.bind (run row12112Orientation.signs 39 0x51baa1b881a6b1a5a86586b3b8738163b372b362a152b832a6328632b532b132a3b8a2b872b8a3b6a8b582b3b8738673b563b263b372b362b83276327283b2635163b372b3626532613251322130) = box12112_4_gram299_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51baa1b881a6b1a5a86586b3b8738163b372b362a152b832a6328632b532b132a3b8a2b872b8a3b6a8b582b3b8738673b563b263b372b362b83276327283b2635163b372b3626532613251322130 box12112_4_gram299_run0_eq (box12112_4_gram299_run32_eq)

def box12112_4_gram299 : Tree 12 := .close 39 0x51baa1b881a6b1a5a86586b3b8738163b372b362a152b832a6328632b532b132a3b8a2b872b8a3b6a8b582b3b8738673b563b263b372b362b83276327283b2635163b372b3626532613251322130
private theorem box12112_4_gram299_checked : box12112_4_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram299_run (by decide +kernel)

private def box12112_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram298_right.bind (run row12112Orientation.signs 17 0x76b3b263b372713292717285b263b372917275327285b263b3727532728351322130))).map Grid.toRows)
private def box12112_4_gram300_run0 : Option (Grid 12) := box12112_4_gram300_run0Rows.map Grid.ofRows
private theorem box12112_4_gram300_run0_eq : (box12112_4_gram298_right.bind (run row12112Orientation.signs 17 0x76b3b263b372713292717285b263b372917275327285b263b3727532728351322130)) = box12112_4_gram300_run0 := by decide +kernel

private theorem box12112_4_gram300_run : box12112_4_gram298_right.bind (run row12112Orientation.signs 17 0x76b3b263b372713292717285b263b372917275327285b263b3727532728351322130) = box12112_4_gram300_run0 :=
  box12112_4_gram300_run0_eq

private def box12112_4_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram300_run0 0 0 3 6 (47365958713137) false).map Grid.toRows)
private def box12112_4_gram300_left : Option (Grid 12) := box12112_4_gram300_leftRows.map Grid.ofRows
private theorem box12112_4_gram300_left_eq : splitChild? row12112Orientation.signs box12112_4_gram300_run0 0 0 3 6 (47365958713137) false = box12112_4_gram300_left := by decide +kernel

private def box12112_4_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram300_run0 0 0 3 6 (47365958713137) true).map Grid.toRows)
private def box12112_4_gram300_right : Option (Grid 12) := box12112_4_gram300_rightRows.map Grid.ofRows
private theorem box12112_4_gram300_right_eq : splitChild? row12112Orientation.signs box12112_4_gram300_run0 0 0 3 6 (47365958713137) true = box12112_4_gram300_right := by decide +kernel

private def box12112_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram300_left.bind (run row12112Orientation.signs 9 0xb1a5a152a2b1b1a5a194b5639162b1326132))).map Grid.toRows)
private def box12112_4_gram301_run0 : Option (Grid 12) := box12112_4_gram301_run0Rows.map Grid.ofRows
private theorem box12112_4_gram301_run0_eq : (box12112_4_gram300_left.bind (run row12112Orientation.signs 9 0xb1a5a152a2b1b1a5a194b5639162b1326132)) = box12112_4_gram301_run0 := by decide +kernel

private theorem box12112_4_gram301_run : box12112_4_gram300_left.bind (run row12112Orientation.signs 9 0xb1a5a152a2b1b1a5a194b5639162b1326132) = box12112_4_gram301_run0 :=
  box12112_4_gram301_run0_eq

def box12112_4_gram301 : Tree 12 := .close 9 0xb1a5a152a2b1b1a5a194b5639162b1326132
private theorem box12112_4_gram301_checked : box12112_4_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram301_run (by decide +kernel)

private def box12112_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram300_right.bind (run row12112Orientation.signs 26 0xb194b983b873b4a2b372b9629362b132a2b142b192714251b32154bab1a57285a194b5637563b263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_4_gram302_run0 : Option (Grid 12) := box12112_4_gram302_run0Rows.map Grid.ofRows
private theorem box12112_4_gram302_run0_eq : (box12112_4_gram300_right.bind (run row12112Orientation.signs 26 0xb194b983b873b4a2b372b9629362b132a2b142b192714251b32154bab1a57285a194b5637563b263b372b36291626532b1326132)) = box12112_4_gram302_run0 := by decide +kernel

private theorem box12112_4_gram302_run : box12112_4_gram300_right.bind (run row12112Orientation.signs 26 0xb194b983b873b4a2b372b9629362b132a2b142b192714251b32154bab1a57285a194b5637563b263b372b36291626532b1326132) = box12112_4_gram302_run0 :=
  box12112_4_gram302_run0_eq

def box12112_4_gram302 : Tree 12 := .close 26 0xb194b983b873b4a2b372b9629362b132a2b142b192714251b32154bab1a57285a194b5637563b263b372b36291626532b1326132
private theorem box12112_4_gram302_checked : box12112_4_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram302_run (by decide +kernel)

def box12112_4_gram300 : Tree 12 := .split 17 0x76b3b263b372713292717285b263b372917275327285b263b3727532728351322130 3 6 (47365958713137) box12112_4_gram301 box12112_4_gram302
private theorem box12112_4_gram300_checked : box12112_4_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram300_run box12112_4_gram300_left_eq box12112_4_gram300_right_eq box12112_4_gram301_checked box12112_4_gram302_checked

def box12112_4_gram298 : Tree 12 := .split 9 0xb263b372b263b372b263b37272857283b263 2 3 (31168712773726) box12112_4_gram299 box12112_4_gram300
private theorem box12112_4_gram298_checked : box12112_4_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram298_run box12112_4_gram298_left_eq box12112_4_gram298_right_eq box12112_4_gram299_checked box12112_4_gram300_checked

private def box12112_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram297_right.bind (run row12112Orientation.signs 23 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652))).map Grid.toRows)
private def box12112_4_gram303_run0 : Option (Grid 12) := box12112_4_gram303_run0Rows.map Grid.ofRows
private theorem box12112_4_gram303_run0_eq : (box12112_4_gram297_right.bind (run row12112Orientation.signs 23 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652)) = box12112_4_gram303_run0 := by decide +kernel

private theorem box12112_4_gram303_run : box12112_4_gram297_right.bind (run row12112Orientation.signs 23 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652) = box12112_4_gram303_run0 :=
  box12112_4_gram303_run0_eq

def box12112_4_gram303 : Tree 12 := .close 23 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b863b563b263b37286327283b263726363828652
private theorem box12112_4_gram303_checked : box12112_4_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram303_run (by decide +kernel)

def box12112_4_gram297 : Tree 12 := .split 9 0x7285b16575637683b5635163516265326132 2 8 (-133852244287611) box12112_4_gram298 box12112_4_gram303
private theorem box12112_4_gram297_checked : box12112_4_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram297_run box12112_4_gram297_left_eq box12112_4_gram297_right_eq box12112_4_gram298_checked box12112_4_gram303_checked

def box12112_4_gram289 : Tree 12 := .split 1 0x2130 3 6 (35262457621391) box12112_4_gram290 box12112_4_gram297
private theorem box12112_4_gram289_checked : box12112_4_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram289_run box12112_4_gram289_left_eq box12112_4_gram289_right_eq box12112_4_gram290_checked box12112_4_gram297_checked

private def box12112_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram288_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130))).map Grid.toRows)
private def box12112_4_gram304_run0 : Option (Grid 12) := box12112_4_gram304_run0Rows.map Grid.ofRows
private theorem box12112_4_gram304_run0_eq : (box12112_4_gram288_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130)) = box12112_4_gram304_run0 := by decide +kernel

private theorem box12112_4_gram304_run : box12112_4_gram288_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130) = box12112_4_gram304_run0 :=
  box12112_4_gram304_run0_eq

private def box12112_4_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram304_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram304_left : Option (Grid 12) := box12112_4_gram304_leftRows.map Grid.ofRows
private theorem box12112_4_gram304_left_eq : splitChild? row12112Orientation.signs box12112_4_gram304_run0 0 0 3 6 (35262457621391) false = box12112_4_gram304_left := by decide +kernel

private def box12112_4_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram304_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram304_right : Option (Grid 12) := box12112_4_gram304_rightRows.map Grid.ofRows
private theorem box12112_4_gram304_right_eq : splitChild? row12112Orientation.signs box12112_4_gram304_run0 0 0 3 6 (35262457621391) true = box12112_4_gram304_right := by decide +kernel

private def box12112_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram304_left.bind (run row12112Orientation.signs 3 0xb162b2636132))).map Grid.toRows)
private def box12112_4_gram305_run0 : Option (Grid 12) := box12112_4_gram305_run0Rows.map Grid.ofRows
private theorem box12112_4_gram305_run0_eq : (box12112_4_gram304_left.bind (run row12112Orientation.signs 3 0xb162b2636132)) = box12112_4_gram305_run0 := by decide +kernel

private theorem box12112_4_gram305_run : box12112_4_gram304_left.bind (run row12112Orientation.signs 3 0xb162b2636132) = box12112_4_gram305_run0 :=
  box12112_4_gram305_run0_eq

private def box12112_4_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram305_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram305_left : Option (Grid 12) := box12112_4_gram305_leftRows.map Grid.ofRows
private theorem box12112_4_gram305_left_eq : splitChild? row12112Orientation.signs box12112_4_gram305_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram305_left := by decide +kernel

private def box12112_4_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram305_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram305_right : Option (Grid 12) := box12112_4_gram305_rightRows.map Grid.ofRows
private theorem box12112_4_gram305_right_eq : splitChild? row12112Orientation.signs box12112_4_gram305_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram305_right := by decide +kernel

private def box12112_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram305_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_4_gram306_run0 : Option (Grid 12) := box12112_4_gram306_run0Rows.map Grid.ofRows
private theorem box12112_4_gram306_run0_eq : (box12112_4_gram305_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_4_gram306_run0 := by decide +kernel

private theorem box12112_4_gram306_run : box12112_4_gram305_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_4_gram306_run0 :=
  box12112_4_gram306_run0_eq

private def box12112_4_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram306_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram306_left : Option (Grid 12) := box12112_4_gram306_leftRows.map Grid.ofRows
private theorem box12112_4_gram306_left_eq : splitChild? row12112Orientation.signs box12112_4_gram306_run0 0 0 2 3 (61999078473407) false = box12112_4_gram306_left := by decide +kernel

private def box12112_4_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram306_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram306_right : Option (Grid 12) := box12112_4_gram306_rightRows.map Grid.ofRows
private theorem box12112_4_gram306_right_eq : splitChild? row12112Orientation.signs box12112_4_gram306_run0 0 0 2 3 (61999078473407) true = box12112_4_gram306_right := by decide +kernel

private def box12112_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram306_left.bind (run row12112Orientation.signs 31 0xb1a5b583b873b563b372b172a1527132a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472839183b2639362753265328132513292712130))).map Grid.toRows)
private def box12112_4_gram307_run0 : Option (Grid 12) := box12112_4_gram307_run0Rows.map Grid.ofRows
private theorem box12112_4_gram307_run0_eq : (box12112_4_gram306_left.bind (run row12112Orientation.signs 31 0xb1a5b583b873b563b372b172a1527132a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472839183b2639362753265328132513292712130)) = box12112_4_gram307_run0 := by decide +kernel

private theorem box12112_4_gram307_run : box12112_4_gram306_left.bind (run row12112Orientation.signs 31 0xb1a5b583b873b563b372b172a1527132a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472839183b2639362753265328132513292712130) = box12112_4_gram307_run0 :=
  box12112_4_gram307_run0_eq

def box12112_4_gram307 : Tree 12 := .close 31 0xb1a5b583b873b563b372b172a1527132a2b1b321b1a5b563b263b372b1727285b263b37275217285a19472839183b2639362753265328132513292712130
private theorem box12112_4_gram307_checked : box12112_4_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram307_run (by decide +kernel)

private def box12112_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram306_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130))).map Grid.toRows)
private def box12112_4_gram308_run0 : Option (Grid 12) := box12112_4_gram308_run0Rows.map Grid.ofRows
private theorem box12112_4_gram308_run0_eq : (box12112_4_gram306_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130)) = box12112_4_gram308_run0 := by decide +kernel

private theorem box12112_4_gram308_run : box12112_4_gram306_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130) = box12112_4_gram308_run0 :=
  box12112_4_gram308_run0_eq

def box12112_4_gram308 : Tree 12 := .close 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130
private theorem box12112_4_gram308_checked : box12112_4_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram308_run (by decide +kernel)

def box12112_4_gram306 : Tree 12 := .split 5 0x72857521728575217283 2 3 (61999078473407) box12112_4_gram307 box12112_4_gram308
private theorem box12112_4_gram306_checked : box12112_4_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram306_run box12112_4_gram306_left_eq box12112_4_gram306_right_eq box12112_4_gram307_checked box12112_4_gram308_checked

private theorem box12112_4_gram309_run : box12112_4_gram305_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram305_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram305_right

private def box12112_4_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram305_right 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram309_left : Option (Grid 12) := box12112_4_gram309_leftRows.map Grid.ofRows
private theorem box12112_4_gram309_left_eq : splitChild? row12112Orientation.signs box12112_4_gram305_right 0 0 2 3 (61999078473407) false = box12112_4_gram309_left := by decide +kernel

private def box12112_4_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram305_right 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram309_right : Option (Grid 12) := box12112_4_gram309_rightRows.map Grid.ofRows
private theorem box12112_4_gram309_right_eq : splitChild? row12112Orientation.signs box12112_4_gram305_right 0 0 2 3 (61999078473407) true = box12112_4_gram309_right := by decide +kernel

private def box12112_4_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram309_left.bind (run row12112Orientation.signs 32 0x91b6b19691a4b194b983b873b3729362a152b832a2b19271b321b1a5b563b263b372b17271327283b263b3727281a1949182813292717283b26381526532613251322130))).map Grid.toRows)
private def box12112_4_gram310_run0 : Option (Grid 12) := box12112_4_gram310_run0Rows.map Grid.ofRows
private theorem box12112_4_gram310_run0_eq : (box12112_4_gram309_left.bind (run row12112Orientation.signs 32 0x91b6b19691a4b194b983b873b3729362a152b832a2b19271b321b1a5b563b263b372b17271327283b263b3727281a1949182813292717283b26381526532613251322130)) = box12112_4_gram310_run0 := by decide +kernel

private def box12112_4_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram310_run0.bind (run row12112Orientation.signs 2 0x91b6b196))).map Grid.toRows)
private def box12112_4_gram310_run32 : Option (Grid 12) := box12112_4_gram310_run32Rows.map Grid.ofRows
private theorem box12112_4_gram310_run32_eq : (box12112_4_gram310_run0.bind (run row12112Orientation.signs 2 0x91b6b196)) = box12112_4_gram310_run32 := by decide +kernel

private theorem box12112_4_gram310_run : box12112_4_gram309_left.bind (run row12112Orientation.signs 34 0x91b6b19691a4b194b983b873b3729362a152b832a2b19271b321b1a5b563b263b372b17271327283b263b3727281a1949182813292717283b26381526532613251322130) = box12112_4_gram310_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x91b6b19691a4b194b983b873b3729362a152b832a2b19271b321b1a5b563b263b372b17271327283b263b3727281a1949182813292717283b26381526532613251322130 box12112_4_gram310_run0_eq (box12112_4_gram310_run32_eq)

def box12112_4_gram310 : Tree 12 := .close 34 0x91b6b19691a4b194b983b873b3729362a152b832a2b19271b321b1a5b563b263b372b17271327283b263b3727281a1949182813292717283b26381526532613251322130
private theorem box12112_4_gram310_checked : box12112_4_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram310_run (by decide +kernel)

private def box12112_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram309_right.bind (run row12112Orientation.signs 17 0x90717285918393627032927175217285752172839062865281325132927172302130))).map Grid.toRows)
private def box12112_4_gram311_run0 : Option (Grid 12) := box12112_4_gram311_run0Rows.map Grid.ofRows
private theorem box12112_4_gram311_run0_eq : (box12112_4_gram309_right.bind (run row12112Orientation.signs 17 0x90717285918393627032927175217285752172839062865281325132927172302130)) = box12112_4_gram311_run0 := by decide +kernel

private theorem box12112_4_gram311_run : box12112_4_gram309_right.bind (run row12112Orientation.signs 17 0x90717285918393627032927175217285752172839062865281325132927172302130) = box12112_4_gram311_run0 :=
  box12112_4_gram311_run0_eq

private def box12112_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram311_run0 0 0 3 6 (23158956529644) false).map Grid.toRows)
private def box12112_4_gram311_left : Option (Grid 12) := box12112_4_gram311_leftRows.map Grid.ofRows
private theorem box12112_4_gram311_left_eq : splitChild? row12112Orientation.signs box12112_4_gram311_run0 0 0 3 6 (23158956529644) false = box12112_4_gram311_left := by decide +kernel

private def box12112_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram311_run0 0 0 3 6 (23158956529644) true).map Grid.toRows)
private def box12112_4_gram311_right : Option (Grid 12) := box12112_4_gram311_rightRows.map Grid.ofRows
private theorem box12112_4_gram311_right_eq : splitChild? row12112Orientation.signs box12112_4_gram311_run0 0 0 3 6 (23158956529644) true = box12112_4_gram311_right := by decide +kernel

private def box12112_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram311_left.bind (run row12112Orientation.signs 32 0x719676b391836183817371b2b3727132b3218690b1a5b563b26372638063b372b1727683b26372638690b376768380638690806390718690918380637063936292718690a1947683918393629062863265326032))).map Grid.toRows)
private def box12112_4_gram312_run0 : Option (Grid 12) := box12112_4_gram312_run0Rows.map Grid.ofRows
private theorem box12112_4_gram312_run0_eq : (box12112_4_gram311_left.bind (run row12112Orientation.signs 32 0x719676b391836183817371b2b3727132b3218690b1a5b563b26372638063b372b1727683b26372638690b376768380638690806390718690918380637063936292718690a1947683918393629062863265326032)) = box12112_4_gram312_run0 := by decide +kernel

private def box12112_4_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram312_run0.bind (run row12112Orientation.signs 10 0x719676b391836183817371b2b3727132b3218690))).map Grid.toRows)
private def box12112_4_gram312_run32 : Option (Grid 12) := box12112_4_gram312_run32Rows.map Grid.ofRows
private theorem box12112_4_gram312_run32_eq : (box12112_4_gram312_run0.bind (run row12112Orientation.signs 10 0x719676b391836183817371b2b3727132b3218690)) = box12112_4_gram312_run32 := by decide +kernel

private theorem box12112_4_gram312_run : box12112_4_gram311_left.bind (run row12112Orientation.signs 42 0x719676b391836183817371b2b3727132b3218690b1a5b563b26372638063b372b1727683b26372638690b376768380638690806390718690918380637063936292718690a1947683918393629062863265326032) = box12112_4_gram312_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x719676b391836183817371b2b3727132b3218690b1a5b563b26372638063b372b1727683b26372638690b376768380638690806390718690918380637063936292718690a1947683918393629062863265326032 box12112_4_gram312_run0_eq (box12112_4_gram312_run32_eq)

def box12112_4_gram312 : Tree 12 := .close 42 0x719676b391836183817371b2b3727132b3218690b1a5b563b26372638063b372b1727683b26372638690b376768380638690806390718690918380637063936292718690a1947683918393629062863265326032
private theorem box12112_4_gram312_checked : box12112_4_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram312_run (by decide +kernel)

private def box12112_4_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram311_right.bind (run row12112Orientation.signs 32 0x719676b376839183817371b2b372b3218690b1a57285b563b263b372b32175bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b26393629062653261326032))).map Grid.toRows)
private def box12112_4_gram313_run0 : Option (Grid 12) := box12112_4_gram313_run0Rows.map Grid.ofRows
private theorem box12112_4_gram313_run0_eq : (box12112_4_gram311_right.bind (run row12112Orientation.signs 32 0x719676b376839183817371b2b372b3218690b1a57285b563b263b372b32175bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b26393629062653261326032)) = box12112_4_gram313_run0 := by decide +kernel

private def box12112_4_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram313_run0.bind (run row12112Orientation.signs 9 0x719676b376839183817371b2b372b3218690))).map Grid.toRows)
private def box12112_4_gram313_run32 : Option (Grid 12) := box12112_4_gram313_run32Rows.map Grid.ofRows
private theorem box12112_4_gram313_run32_eq : (box12112_4_gram313_run0.bind (run row12112Orientation.signs 9 0x719676b376839183817371b2b372b3218690)) = box12112_4_gram313_run32 := by decide +kernel

private theorem box12112_4_gram313_run : box12112_4_gram311_right.bind (run row12112Orientation.signs 41 0x719676b376839183817371b2b372b3218690b1a57285b563b263b372b32175bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b26393629062653261326032) = box12112_4_gram313_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x719676b376839183817371b2b372b3218690b1a57285b563b263b372b32175bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b26393629062653261326032 box12112_4_gram313_run0_eq (box12112_4_gram313_run32_eq)

def box12112_4_gram313 : Tree 12 := .close 41 0x719676b376839183817371b2b372b3218690b1a57285b563b263b372b32175bab1a57285b563b263b372b172907175bab563b2637063b372a721b263b372a251a19476839183b26393629062653261326032
private theorem box12112_4_gram313_checked : box12112_4_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram313_run (by decide +kernel)

def box12112_4_gram311 : Tree 12 := .split 17 0x90717285918393627032927175217285752172839062865281325132927172302130 3 6 (23158956529644) box12112_4_gram312 box12112_4_gram313
private theorem box12112_4_gram311_checked : box12112_4_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram311_run box12112_4_gram311_left_eq box12112_4_gram311_right_eq box12112_4_gram312_checked box12112_4_gram313_checked

def box12112_4_gram309 : Tree 12 := .split 0 0x0 2 3 (61999078473407) box12112_4_gram310 box12112_4_gram311
private theorem box12112_4_gram309_checked : box12112_4_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram309_run box12112_4_gram309_left_eq box12112_4_gram309_right_eq box12112_4_gram310_checked box12112_4_gram311_checked

def box12112_4_gram305 : Tree 12 := .split 3 0xb162b2636132 2 8 (-133852244287611) box12112_4_gram306 box12112_4_gram309
private theorem box12112_4_gram305_checked : box12112_4_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram305_run box12112_4_gram305_left_eq box12112_4_gram305_right_eq box12112_4_gram306_checked box12112_4_gram309_checked

private def box12112_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram304_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132))).map Grid.toRows)
private def box12112_4_gram314_run0 : Option (Grid 12) := box12112_4_gram314_run0Rows.map Grid.ofRows
private theorem box12112_4_gram314_run0_eq : (box12112_4_gram304_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132)) = box12112_4_gram314_run0 := by decide +kernel

private theorem box12112_4_gram314_run : box12112_4_gram304_right.bind (run row12112Orientation.signs 6 0x7563b1657683b563b2636132) = box12112_4_gram314_run0 :=
  box12112_4_gram314_run0_eq

private def box12112_4_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram314_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram314_left : Option (Grid 12) := box12112_4_gram314_leftRows.map Grid.ofRows
private theorem box12112_4_gram314_left_eq : splitChild? row12112Orientation.signs box12112_4_gram314_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram314_left := by decide +kernel

private def box12112_4_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram314_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram314_right : Option (Grid 12) := box12112_4_gram314_rightRows.map Grid.ofRows
private theorem box12112_4_gram314_right_eq : splitChild? row12112Orientation.signs box12112_4_gram314_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram314_right := by decide +kernel

private def box12112_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram314_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283))).map Grid.toRows)
private def box12112_4_gram315_run0 : Option (Grid 12) := box12112_4_gram315_run0Rows.map Grid.ofRows
private theorem box12112_4_gram315_run0_eq : (box12112_4_gram314_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283)) = box12112_4_gram315_run0 := by decide +kernel

private theorem box12112_4_gram315_run : box12112_4_gram314_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283) = box12112_4_gram315_run0 :=
  box12112_4_gram315_run0_eq

private def box12112_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram315_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram315_left : Option (Grid 12) := box12112_4_gram315_leftRows.map Grid.ofRows
private theorem box12112_4_gram315_left_eq : splitChild? row12112Orientation.signs box12112_4_gram315_run0 0 0 2 3 (61999078473407) false = box12112_4_gram315_left := by decide +kernel

private def box12112_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram315_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram315_right : Option (Grid 12) := box12112_4_gram315_rightRows.map Grid.ofRows
private theorem box12112_4_gram315_right_eq : splitChild? row12112Orientation.signs box12112_4_gram315_run0 0 0 2 3 (61999078473407) true = box12112_4_gram315_right := by decide +kernel

private def box12112_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram315_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_4_gram316_run0 : Option (Grid 12) := box12112_4_gram316_run0Rows.map Grid.ofRows
private theorem box12112_4_gram316_run0_eq : (box12112_4_gram315_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_4_gram316_run0 := by decide +kernel

private theorem box12112_4_gram316_run : box12112_4_gram315_left.bind (run row12112Orientation.signs 30 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_4_gram316_run0 :=
  box12112_4_gram316_run0_eq

def box12112_4_gram316 : Tree 12 := .close 30 0xb1a5a194b583b873b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_4_gram316_checked : box12112_4_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram316_run (by decide +kernel)

private def box12112_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram315_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a1947283918371839362815281325132927175212130))).map Grid.toRows)
private def box12112_4_gram317_run0 : Option (Grid 12) := box12112_4_gram317_run0Rows.map Grid.ofRows
private theorem box12112_4_gram317_run0_eq : (box12112_4_gram315_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a1947283918371839362815281325132927175212130)) = box12112_4_gram317_run0 := by decide +kernel

private theorem box12112_4_gram317_run : box12112_4_gram315_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a1947283918371839362815281325132927175212130) = box12112_4_gram317_run0 :=
  box12112_4_gram317_run0_eq

def box12112_4_gram317 : Tree 12 := .close 25 0x21b7b1a5a194b563b263b372a9417285b263b372a172a25175217285a1947283918371839362815281325132927175212130
private theorem box12112_4_gram317_checked : box12112_4_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram317_run (by decide +kernel)

def box12112_4_gram315 : Tree 12 := .split 9 0x728575217285752172857521728575217283 2 3 (61999078473407) box12112_4_gram316 box12112_4_gram317
private theorem box12112_4_gram315_checked : box12112_4_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram315_run box12112_4_gram315_left_eq box12112_4_gram315_right_eq box12112_4_gram316_checked box12112_4_gram317_checked

private def box12112_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram314_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_4_gram318_run0 : Option (Grid 12) := box12112_4_gram318_run0Rows.map Grid.ofRows
private theorem box12112_4_gram318_run0_eq : (box12112_4_gram314_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_4_gram318_run0 := by decide +kernel

private theorem box12112_4_gram318_run : box12112_4_gram314_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_4_gram318_run0 :=
  box12112_4_gram318_run0_eq

private def box12112_4_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram318_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram318_left : Option (Grid 12) := box12112_4_gram318_leftRows.map Grid.ofRows
private theorem box12112_4_gram318_left_eq : splitChild? row12112Orientation.signs box12112_4_gram318_run0 0 0 2 3 (61999078473407) false = box12112_4_gram318_left := by decide +kernel

private def box12112_4_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram318_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram318_right : Option (Grid 12) := box12112_4_gram318_rightRows.map Grid.ofRows
private theorem box12112_4_gram318_right_eq : splitChild? row12112Orientation.signs box12112_4_gram318_run0 0 0 2 3 (61999078473407) true = box12112_4_gram318_right := by decide +kernel

private def box12112_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram318_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130))).map Grid.toRows)
private def box12112_4_gram319_run0 : Option (Grid 12) := box12112_4_gram319_run0Rows.map Grid.ofRows
private theorem box12112_4_gram319_run0_eq : (box12112_4_gram318_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130)) = box12112_4_gram319_run0 := by decide +kernel

private theorem box12112_4_gram319_run : box12112_4_gram318_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130) = box12112_4_gram319_run0 :=
  box12112_4_gram319_run0_eq

def box12112_4_gram319 : Tree 12 := .close 16 0x21b7b1a5b563b263b372713272837285a1947563916265326132513292712130
private theorem box12112_4_gram319_checked : box12112_4_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram319_run (by decide +kernel)

private def box12112_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram318_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563b263916265326132513292712130))).map Grid.toRows)
private def box12112_4_gram320_run0 : Option (Grid 12) := box12112_4_gram320_run0Rows.map Grid.ofRows
private theorem box12112_4_gram320_run0_eq : (box12112_4_gram318_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563b263916265326132513292712130)) = box12112_4_gram320_run0 := by decide +kernel

private def box12112_4_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram320_run0.bind (run row12112Orientation.signs 20 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b321))).map Grid.toRows)
private def box12112_4_gram320_run32 : Option (Grid 12) := box12112_4_gram320_run32Rows.map Grid.ofRows
private theorem box12112_4_gram320_run32_eq : (box12112_4_gram320_run0.bind (run row12112Orientation.signs 20 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b321)) = box12112_4_gram320_run32 := by decide +kernel

private theorem box12112_4_gram320_run : box12112_4_gram318_right.bind (run row12112Orientation.signs 52 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563b263916265326132513292712130) = box12112_4_gram320_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563b263916265326132513292712130 box12112_4_gram320_run0_eq (box12112_4_gram320_run32_eq)

def box12112_4_gram320 : Tree 12 := .close 52 0xb1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b17285b263b372b172a152a2b1b32175bab1a57285b563b263b372b172b32175bab1a5b563b263b372b263b372b263b372a7217285a25175217285a19472837563b263916265326132513292712130
private theorem box12112_4_gram320_checked : box12112_4_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram320_run (by decide +kernel)

def box12112_4_gram318 : Tree 12 := .split 2 0x91727285 2 3 (61999078473407) box12112_4_gram319 box12112_4_gram320
private theorem box12112_4_gram318_checked : box12112_4_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram314_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram318_run box12112_4_gram318_left_eq box12112_4_gram318_right_eq box12112_4_gram319_checked box12112_4_gram320_checked

def box12112_4_gram314 : Tree 12 := .split 6 0x7563b1657683b563b2636132 2 8 (-133852244287611) box12112_4_gram315 box12112_4_gram318
private theorem box12112_4_gram314_checked : box12112_4_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram314_run box12112_4_gram314_left_eq box12112_4_gram314_right_eq box12112_4_gram315_checked box12112_4_gram318_checked

def box12112_4_gram304 : Tree 12 := .split 7 0x5132512072835063653260322130 3 6 (35262457621391) box12112_4_gram305 box12112_4_gram314
private theorem box12112_4_gram304_checked : box12112_4_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram304_run box12112_4_gram304_left_eq box12112_4_gram304_right_eq box12112_4_gram305_checked box12112_4_gram314_checked

def box12112_4_gram288 : Tree 12 := .split 0 0x0 2 3 (46583895623567) box12112_4_gram289 box12112_4_gram304
theorem box12112_4_gram288_checked : box12112_4_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram270_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram288_run box12112_4_gram288_left_eq box12112_4_gram288_right_eq box12112_4_gram289_checked box12112_4_gram304_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
