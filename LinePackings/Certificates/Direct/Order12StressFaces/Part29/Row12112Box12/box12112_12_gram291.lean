module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_12_gram291_run : box12112_12_gram290_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram290_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram290_left

private def box12112_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram290_left 0 0 2 3 (52774246781114) false).map Grid.toRows)
private def box12112_12_gram291_left : Option (Grid 12) := box12112_12_gram291_leftRows.map Grid.ofRows
private theorem box12112_12_gram291_left_eq : splitChild? row12112Orientation.signs box12112_12_gram290_left 0 0 2 3 (52774246781114) false = box12112_12_gram291_left := by decide +kernel

private def box12112_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram290_left 0 0 2 3 (52774246781114) true).map Grid.toRows)
private def box12112_12_gram291_right : Option (Grid 12) := box12112_12_gram291_rightRows.map Grid.ofRows
private theorem box12112_12_gram291_right_eq : splitChild? row12112Orientation.signs box12112_12_gram290_left 0 0 2 3 (52774246781114) true = box12112_12_gram291_right := by decide +kernel

private def box12112_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram291_left.bind (run row12112Orientation.signs 5 0x72637683865265322130))).map Grid.toRows)
private def box12112_12_gram292_run0 : Option (Grid 12) := box12112_12_gram292_run0Rows.map Grid.ofRows
private theorem box12112_12_gram292_run0_eq : (box12112_12_gram291_left.bind (run row12112Orientation.signs 5 0x72637683865265322130)) = box12112_12_gram292_run0 := by decide +kernel

private theorem box12112_12_gram292_run : box12112_12_gram291_left.bind (run row12112Orientation.signs 5 0x72637683865265322130) = box12112_12_gram292_run0 :=
  box12112_12_gram292_run0_eq

private def box12112_12_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram292_run0 0 0 3 6 (-9700476232996) false).map Grid.toRows)
private def box12112_12_gram292_left : Option (Grid 12) := box12112_12_gram292_leftRows.map Grid.ofRows
private theorem box12112_12_gram292_left_eq : splitChild? row12112Orientation.signs box12112_12_gram292_run0 0 0 3 6 (-9700476232996) false = box12112_12_gram292_left := by decide +kernel

private def box12112_12_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram292_run0 0 0 3 6 (-9700476232996) true).map Grid.toRows)
private def box12112_12_gram292_right : Option (Grid 12) := box12112_12_gram292_rightRows.map Grid.ofRows
private theorem box12112_12_gram292_right_eq : splitChild? row12112Orientation.signs box12112_12_gram292_run0 0 0 3 6 (-9700476232996) true = box12112_12_gram292_right := by decide +kernel

private def box12112_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram292_left.bind (run row12112Orientation.signs 7 0x5162653253867683b26386326132))).map Grid.toRows)
private def box12112_12_gram293_run0 : Option (Grid 12) := box12112_12_gram293_run0Rows.map Grid.ofRows
private theorem box12112_12_gram293_run0_eq : (box12112_12_gram292_left.bind (run row12112Orientation.signs 7 0x5162653253867683b26386326132)) = box12112_12_gram293_run0 := by decide +kernel

private theorem box12112_12_gram293_run : box12112_12_gram292_left.bind (run row12112Orientation.signs 7 0x5162653253867683b26386326132) = box12112_12_gram293_run0 :=
  box12112_12_gram293_run0_eq

private def box12112_12_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram293_run0 0 0 2 8 (-90683233249376) false).map Grid.toRows)
private def box12112_12_gram293_left : Option (Grid 12) := box12112_12_gram293_leftRows.map Grid.ofRows
private theorem box12112_12_gram293_left_eq : splitChild? row12112Orientation.signs box12112_12_gram293_run0 0 0 2 8 (-90683233249376) false = box12112_12_gram293_left := by decide +kernel

private def box12112_12_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram293_run0 0 0 2 8 (-90683233249376) true).map Grid.toRows)
private def box12112_12_gram293_right : Option (Grid 12) := box12112_12_gram293_rightRows.map Grid.ofRows
private theorem box12112_12_gram293_right_eq : splitChild? row12112Orientation.signs box12112_12_gram293_run0 0 0 2 8 (-90683233249376) true = box12112_12_gram293_right := by decide +kernel

private def box12112_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram293_left.bind (run row12112Orientation.signs 32 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b2635163b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b863b372b2767283))).map Grid.toRows)
private def box12112_12_gram294_run0 : Option (Grid 12) := box12112_12_gram294_run0Rows.map Grid.ofRows
private theorem box12112_12_gram294_run0_eq : (box12112_12_gram293_left.bind (run row12112Orientation.signs 32 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b2635163b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b863b372b2767283)) = box12112_12_gram294_run0 := by decide +kernel

private def box12112_12_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram294_run0.bind (run row12112Orientation.signs 3 0xb1a5a152b532))).map Grid.toRows)
private def box12112_12_gram294_run32 : Option (Grid 12) := box12112_12_gram294_run32Rows.map Grid.ofRows
private theorem box12112_12_gram294_run32_eq : (box12112_12_gram294_run0.bind (run row12112Orientation.signs 3 0xb1a5a152b532)) = box12112_12_gram294_run32 := by decide +kernel

private theorem box12112_12_gram294_run : box12112_12_gram293_left.bind (run row12112Orientation.signs 35 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b2635163b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b863b372b2767283) = box12112_12_gram294_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b2635163b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b863b372b2767283 box12112_12_gram294_run0_eq (box12112_12_gram294_run32_eq)

def box12112_12_gram294 : Tree 12 := .close 35 0xb1a5a152b532b13251322130a2b832b8b3875386a8b586b3b873b563b2635163b832b387b873b263b832b387b873b863b263b387b873b863b387b873b173b863b372b2767283
private theorem box12112_12_gram294_checked : box12112_12_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram293_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram294_run (by decide +kernel)

private def box12112_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram293_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_12_gram295_run0 : Option (Grid 12) := box12112_12_gram295_run0Rows.map Grid.ofRows
private theorem box12112_12_gram295_run0_eq : (box12112_12_gram293_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_12_gram295_run0 := by decide +kernel

private theorem box12112_12_gram295_run : box12112_12_gram293_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_12_gram295_run0 :=
  box12112_12_gram295_run0_eq

def box12112_12_gram295 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_12_gram295_checked : box12112_12_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram295_run (by decide +kernel)

def box12112_12_gram293 : Tree 12 := .split 7 0x5162653253867683b26386326132 2 8 (-90683233249376) box12112_12_gram294 box12112_12_gram295
private theorem box12112_12_gram293_checked : box12112_12_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram293_run box12112_12_gram293_left_eq box12112_12_gram293_right_eq box12112_12_gram294_checked box12112_12_gram295_checked

private def box12112_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram292_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832b1328132613251322130a2b8a3b7b3875386a8b5a265b873b863b563b2636532b38753863286b873b173b8635186b37676838263816386325162865265326132))).map Grid.toRows)
private def box12112_12_gram296_run0 : Option (Grid 12) := box12112_12_gram296_run0Rows.map Grid.ofRows
private theorem box12112_12_gram296_run0_eq : (box12112_12_gram292_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832b1328132613251322130a2b8a3b7b3875386a8b5a265b873b863b563b2636532b38753863286b873b173b8635186b37676838263816386325162865265326132)) = box12112_12_gram296_run0 := by decide +kernel

private def box12112_12_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram296_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832))).map Grid.toRows)
private def box12112_12_gram296_run32 : Option (Grid 12) := box12112_12_gram296_run32Rows.map Grid.ofRows
private theorem box12112_12_gram296_run32_eq : (box12112_12_gram296_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832)) = box12112_12_gram296_run32 := by decide +kernel

private theorem box12112_12_gram296_run : box12112_12_gram292_right.bind (run row12112Orientation.signs 43 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832b1328132613251322130a2b8a3b7b3875386a8b5a265b873b863b563b2636532b38753863286b873b173b8635186b37676838263816386325162865265326132) = box12112_12_gram296_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832b1328132613251322130a2b8a3b7b3875386a8b5a265b873b863b563b2636532b38753863286b873b173b8635186b37676838263816386325162865265326132 box12112_12_gram296_run0_eq (box12112_12_gram296_run32_eq)

def box12112_12_gram296 : Tree 12 := .close 43 0x51baa1b8a186a8b5b1a586b3b873b563a653a182b832b1328132613251322130a2b8a3b7b3875386a8b5a265b873b863b563b2636532b38753863286b873b173b8635186b37676838263816386325162865265326132
private theorem box12112_12_gram296_checked : box12112_12_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram296_run (by decide +kernel)

def box12112_12_gram292 : Tree 12 := .split 5 0x72637683865265322130 3 6 (-9700476232996) box12112_12_gram293 box12112_12_gram296
private theorem box12112_12_gram292_checked : box12112_12_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram292_run box12112_12_gram292_left_eq box12112_12_gram292_right_eq box12112_12_gram293_checked box12112_12_gram296_checked

private def box12112_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram291_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_12_gram297_run0 : Option (Grid 12) := box12112_12_gram297_run0Rows.map Grid.ofRows
private theorem box12112_12_gram297_run0_eq : (box12112_12_gram291_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_12_gram297_run0 := by decide +kernel

private theorem box12112_12_gram297_run : box12112_12_gram291_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_12_gram297_run0 :=
  box12112_12_gram297_run0_eq

private def box12112_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram297_run0 0 0 3 6 (-9700476232996) false).map Grid.toRows)
private def box12112_12_gram297_left : Option (Grid 12) := box12112_12_gram297_leftRows.map Grid.ofRows
private theorem box12112_12_gram297_left_eq : splitChild? row12112Orientation.signs box12112_12_gram297_run0 0 0 3 6 (-9700476232996) false = box12112_12_gram297_left := by decide +kernel

private def box12112_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram297_run0 0 0 3 6 (-9700476232996) true).map Grid.toRows)
private def box12112_12_gram297_right : Option (Grid 12) := box12112_12_gram297_rightRows.map Grid.ofRows
private theorem box12112_12_gram297_right_eq : splitChild? row12112Orientation.signs box12112_12_gram297_run0 0 0 3 6 (-9700476232996) true = box12112_12_gram297_right := by decide +kernel

private def box12112_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram297_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_12_gram298_run0 : Option (Grid 12) := box12112_12_gram298_run0Rows.map Grid.ofRows
private theorem box12112_12_gram298_run0_eq : (box12112_12_gram297_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_12_gram298_run0 := by decide +kernel

private theorem box12112_12_gram298_run : box12112_12_gram297_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_12_gram298_run0 :=
  box12112_12_gram298_run0_eq

private def box12112_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram298_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram298_left : Option (Grid 12) := box12112_12_gram298_leftRows.map Grid.ofRows
private theorem box12112_12_gram298_left_eq : splitChild? row12112Orientation.signs box12112_12_gram298_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram298_left := by decide +kernel

private def box12112_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram298_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram298_right : Option (Grid 12) := box12112_12_gram298_rightRows.map Grid.ofRows
private theorem box12112_12_gram298_right_eq : splitChild? row12112Orientation.signs box12112_12_gram298_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram298_right := by decide +kernel

private theorem box12112_12_gram299_run : box12112_12_gram298_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram298_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram298_left

private def box12112_12_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram298_left 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram299_left : Option (Grid 12) := box12112_12_gram299_leftRows.map Grid.ofRows
private theorem box12112_12_gram299_left_eq : splitChild? row12112Orientation.signs box12112_12_gram298_left 0 0 2 3 (69129316128682) false = box12112_12_gram299_left := by decide +kernel

private def box12112_12_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram298_left 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram299_right : Option (Grid 12) := box12112_12_gram299_rightRows.map Grid.ofRows
private theorem box12112_12_gram299_right_eq : splitChild? row12112Orientation.signs box12112_12_gram298_left 0 0 2 3 (69129316128682) true = box12112_12_gram299_right := by decide +kernel

private def box12112_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram299_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130))).map Grid.toRows)
private def box12112_12_gram300_run0 : Option (Grid 12) := box12112_12_gram300_run0Rows.map Grid.ofRows
private theorem box12112_12_gram300_run0_eq : (box12112_12_gram299_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130)) = box12112_12_gram300_run0 := by decide +kernel

private theorem box12112_12_gram300_run : box12112_12_gram299_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130) = box12112_12_gram300_run0 :=
  box12112_12_gram300_run0_eq

private def box12112_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram300_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram300_left : Option (Grid 12) := box12112_12_gram300_leftRows.map Grid.ofRows
private theorem box12112_12_gram300_left_eq : splitChild? row12112Orientation.signs box12112_12_gram300_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram300_left := by decide +kernel

private def box12112_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram300_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram300_right : Option (Grid 12) := box12112_12_gram300_rightRows.map Grid.ofRows
private theorem box12112_12_gram300_right_eq : splitChild? row12112Orientation.signs box12112_12_gram300_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram300_right := by decide +kernel

private def box12112_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram300_left.bind (run row12112Orientation.signs 32 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3726532))).map Grid.toRows)
private def box12112_12_gram301_run0 : Option (Grid 12) := box12112_12_gram301_run0Rows.map Grid.ofRows
private theorem box12112_12_gram301_run0_eq : (box12112_12_gram300_left.bind (run row12112Orientation.signs 32 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3726532)) = box12112_12_gram301_run0 := by decide +kernel

private def box12112_12_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram301_run0.bind (run row12112Orientation.signs 4 0x8673b2637263b372))).map Grid.toRows)
private def box12112_12_gram301_run32 : Option (Grid 12) := box12112_12_gram301_run32Rows.map Grid.ofRows
private theorem box12112_12_gram301_run32_eq : (box12112_12_gram301_run0.bind (run row12112Orientation.signs 4 0x8673b2637263b372)) = box12112_12_gram301_run32 := by decide +kernel

private theorem box12112_12_gram301_run : box12112_12_gram300_left.bind (run row12112Orientation.signs 36 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3726532) = box12112_12_gram301_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3726532 box12112_12_gram301_run0_eq (box12112_12_gram301_run32_eq)

private def box12112_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram301_run32 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram301_left : Option (Grid 12) := box12112_12_gram301_leftRows.map Grid.ofRows
private theorem box12112_12_gram301_left_eq : splitChild? row12112Orientation.signs box12112_12_gram301_run32 0 0 2 8 (-101493843031803) false = box12112_12_gram301_left := by decide +kernel

private def box12112_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram301_run32 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram301_right : Option (Grid 12) := box12112_12_gram301_rightRows.map Grid.ofRows
private theorem box12112_12_gram301_right_eq : splitChild? row12112Orientation.signs box12112_12_gram301_run32 0 0 2 8 (-101493843031803) true = box12112_12_gram301_right := by decide +kernel

private def box12112_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram301_left.bind (run row12112Orientation.signs 12 0xb273b321b1a5a1947283b5636582538291825182b1328132))).map Grid.toRows)
private def box12112_12_gram302_run0 : Option (Grid 12) := box12112_12_gram302_run0Rows.map Grid.ofRows
private theorem box12112_12_gram302_run0_eq : (box12112_12_gram301_left.bind (run row12112Orientation.signs 12 0xb273b321b1a5a1947283b5636582538291825182b1328132)) = box12112_12_gram302_run0 := by decide +kernel

private theorem box12112_12_gram302_run : box12112_12_gram301_left.bind (run row12112Orientation.signs 12 0xb273b321b1a5a1947283b5636582538291825182b1328132) = box12112_12_gram302_run0 :=
  box12112_12_gram302_run0_eq

def box12112_12_gram302 : Tree 12 := .close 12 0xb273b321b1a5a1947283b5636582538291825182b1328132
private theorem box12112_12_gram302_checked : box12112_12_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram302_run (by decide +kernel)

private def box12112_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram301_right.bind (run row12112Orientation.signs 25 0xb073b063b3627032603232b1b231b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281))).map Grid.toRows)
private def box12112_12_gram303_run0 : Option (Grid 12) := box12112_12_gram303_run0Rows.map Grid.ofRows
private theorem box12112_12_gram303_run0_eq : (box12112_12_gram301_right.bind (run row12112Orientation.signs 25 0xb073b063b3627032603232b1b231b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281)) = box12112_12_gram303_run0 := by decide +kernel

private theorem box12112_12_gram303_run : box12112_12_gram301_right.bind (run row12112Orientation.signs 25 0xb073b063b3627032603232b1b231b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281) = box12112_12_gram303_run0 :=
  box12112_12_gram303_run0_eq

def box12112_12_gram303 : Tree 12 := .close 25 0xb073b063b3627032603232b1b231b321b387b1a5a1947283b873b863b563b2636582538291825182b3728632b13281327281
private theorem box12112_12_gram303_checked : box12112_12_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram303_run (by decide +kernel)

def box12112_12_gram301 : Tree 12 := .split 36 0x8673b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3726532 2 8 (-101493843031803) box12112_12_gram302 box12112_12_gram303
private theorem box12112_12_gram301_checked : box12112_12_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram301_run box12112_12_gram301_left_eq box12112_12_gram301_right_eq box12112_12_gram302_checked box12112_12_gram303_checked

private def box12112_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram300_right.bind (run row12112Orientation.signs 32 0x825151bab1a5a194b5639182a1526532b1325132a2b8b38753869286a8b5b8738673b563b2636532b387538676b3b8738673b863b387b873b863b38776b3b873b863b37286326532))).map Grid.toRows)
private def box12112_12_gram304_run0 : Option (Grid 12) := box12112_12_gram304_run0Rows.map Grid.ofRows
private theorem box12112_12_gram304_run0_eq : (box12112_12_gram300_right.bind (run row12112Orientation.signs 32 0x825151bab1a5a194b5639182a1526532b1325132a2b8b38753869286a8b5b8738673b563b2636532b387538676b3b8738673b863b387b873b863b38776b3b873b863b37286326532)) = box12112_12_gram304_run0 := by decide +kernel

private def box12112_12_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram304_run0.bind (run row12112Orientation.signs 4 0x825151bab1a5a194))).map Grid.toRows)
private def box12112_12_gram304_run32 : Option (Grid 12) := box12112_12_gram304_run32Rows.map Grid.ofRows
private theorem box12112_12_gram304_run32_eq : (box12112_12_gram304_run0.bind (run row12112Orientation.signs 4 0x825151bab1a5a194)) = box12112_12_gram304_run32 := by decide +kernel

private theorem box12112_12_gram304_run : box12112_12_gram300_right.bind (run row12112Orientation.signs 36 0x825151bab1a5a194b5639182a1526532b1325132a2b8b38753869286a8b5b8738673b563b2636532b387538676b3b8738673b863b387b873b863b38776b3b873b863b37286326532) = box12112_12_gram304_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x825151bab1a5a194b5639182a1526532b1325132a2b8b38753869286a8b5b8738673b563b2636532b387538676b3b8738673b863b387b873b863b38776b3b873b863b37286326532 box12112_12_gram304_run0_eq (box12112_12_gram304_run32_eq)

def box12112_12_gram304 : Tree 12 := .close 36 0x825151bab1a5a194b5639182a1526532b1325132a2b8b38753869286a8b5b8738673b563b2636532b387538676b3b8738673b863b387b873b863b38776b3b873b863b37286326532
private theorem box12112_12_gram304_checked : box12112_12_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram304_run (by decide +kernel)

def box12112_12_gram300 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b276b1657683863281327283865281526532613251322130 3 6 (-21694348053361) box12112_12_gram301 box12112_12_gram304
private theorem box12112_12_gram300_checked : box12112_12_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram300_run box12112_12_gram300_left_eq box12112_12_gram300_right_eq box12112_12_gram301_checked box12112_12_gram304_checked

private def box12112_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram299_right.bind (run row12112Orientation.signs 5 0x92717283863251322130))).map Grid.toRows)
private def box12112_12_gram305_run0 : Option (Grid 12) := box12112_12_gram305_run0Rows.map Grid.ofRows
private theorem box12112_12_gram305_run0_eq : (box12112_12_gram299_right.bind (run row12112Orientation.signs 5 0x92717283863251322130)) = box12112_12_gram305_run0 := by decide +kernel

private theorem box12112_12_gram305_run : box12112_12_gram299_right.bind (run row12112Orientation.signs 5 0x92717283863251322130) = box12112_12_gram305_run0 :=
  box12112_12_gram305_run0_eq

private def box12112_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram305_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram305_left : Option (Grid 12) := box12112_12_gram305_leftRows.map Grid.ofRows
private theorem box12112_12_gram305_left_eq : splitChild? row12112Orientation.signs box12112_12_gram305_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram305_left := by decide +kernel

private def box12112_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram305_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram305_right : Option (Grid 12) := box12112_12_gram305_rightRows.map Grid.ofRows
private theorem box12112_12_gram305_right_eq : splitChild? row12112Orientation.signs box12112_12_gram305_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram305_right := by decide +kernel

private def box12112_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram305_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032))).map Grid.toRows)
private def box12112_12_gram306_run0 : Option (Grid 12) := box12112_12_gram306_run0Rows.map Grid.ofRows
private theorem box12112_12_gram306_run0_eq : (box12112_12_gram305_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032)) = box12112_12_gram306_run0 := by decide +kernel

private theorem box12112_12_gram306_run : box12112_12_gram305_left.bind (run row12112Orientation.signs 10 0x9021867381737632713270327283726361326032) = box12112_12_gram306_run0 :=
  box12112_12_gram306_run0_eq

private def box12112_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram306_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram306_left : Option (Grid 12) := box12112_12_gram306_leftRows.map Grid.ofRows
private theorem box12112_12_gram306_left_eq : splitChild? row12112Orientation.signs box12112_12_gram306_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram306_left := by decide +kernel

private def box12112_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram306_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram306_right : Option (Grid 12) := box12112_12_gram306_rightRows.map Grid.ofRows
private theorem box12112_12_gram306_right_eq : splitChild? row12112Orientation.signs box12112_12_gram306_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram306_right := by decide +kernel

private def box12112_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram306_left.bind (run row12112Orientation.signs 8 0x82969286927172837183918286328132))).map Grid.toRows)
private def box12112_12_gram307_run0 : Option (Grid 12) := box12112_12_gram307_run0Rows.map Grid.ofRows
private theorem box12112_12_gram307_run0_eq : (box12112_12_gram306_left.bind (run row12112Orientation.signs 8 0x82969286927172837183918286328132)) = box12112_12_gram307_run0 := by decide +kernel

private theorem box12112_12_gram307_run : box12112_12_gram306_left.bind (run row12112Orientation.signs 8 0x82969286927172837183918286328132) = box12112_12_gram307_run0 :=
  box12112_12_gram307_run0_eq

def box12112_12_gram307 : Tree 12 := .close 8 0x82969286927172837183918286328132
private theorem box12112_12_gram307_checked : box12112_12_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram306_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram307_run (by decide +kernel)

private def box12112_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram306_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032))).map Grid.toRows)
private def box12112_12_gram308_run0 : Option (Grid 12) := box12112_12_gram308_run0Rows.map Grid.ofRows
private theorem box12112_12_gram308_run0_eq : (box12112_12_gram306_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032)) = box12112_12_gram308_run0 := by decide +kernel

private theorem box12112_12_gram308_run : box12112_12_gram306_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032) = box12112_12_gram308_run0 :=
  box12112_12_gram308_run0_eq

def box12112_12_gram308 : Tree 12 := .close 19 0x6194648384914391869091829082936290529271907195869286658291825082863281328032
private theorem box12112_12_gram308_checked : box12112_12_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram308_run (by decide +kernel)

def box12112_12_gram306 : Tree 12 := .split 10 0x9021867381737632713270327283726361326032 2 8 (-101493843031803) box12112_12_gram307 box12112_12_gram308
private theorem box12112_12_gram306_checked : box12112_12_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram306_run box12112_12_gram306_left_eq box12112_12_gram306_right_eq box12112_12_gram307_checked box12112_12_gram308_checked

private def box12112_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram305_right.bind (run row12112Orientation.signs 7 0x7063902176839063936261326032))).map Grid.toRows)
private def box12112_12_gram309_run0 : Option (Grid 12) := box12112_12_gram309_run0Rows.map Grid.ofRows
private theorem box12112_12_gram309_run0_eq : (box12112_12_gram305_right.bind (run row12112Orientation.signs 7 0x7063902176839063936261326032)) = box12112_12_gram309_run0 := by decide +kernel

private theorem box12112_12_gram309_run : box12112_12_gram305_right.bind (run row12112Orientation.signs 7 0x7063902176839063936261326032) = box12112_12_gram309_run0 :=
  box12112_12_gram309_run0_eq

private def box12112_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram309_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram309_left : Option (Grid 12) := box12112_12_gram309_leftRows.map Grid.ofRows
private theorem box12112_12_gram309_left_eq : splitChild? row12112Orientation.signs box12112_12_gram309_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram309_left := by decide +kernel

private def box12112_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram309_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram309_right : Option (Grid 12) := box12112_12_gram309_rightRows.map Grid.ofRows
private theorem box12112_12_gram309_right_eq : splitChild? row12112Orientation.signs box12112_12_gram309_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram309_right := by decide +kernel

private def box12112_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram309_left.bind (run row12112Orientation.signs 32 0x864186908490619890869052849192719071869092869183806386929582508293629052713270329271907192867283863281328690728570639582956286528152653251325032927190717521768372839183538286328132))).map Grid.toRows)
private def box12112_12_gram310_run0 : Option (Grid 12) := box12112_12_gram310_run0Rows.map Grid.ofRows
private theorem box12112_12_gram310_run0_eq : (box12112_12_gram309_left.bind (run row12112Orientation.signs 32 0x864186908490619890869052849192719071869092869183806386929582508293629052713270329271907192867283863281328690728570639582956286528152653251325032927190717521768372839183538286328132)) = box12112_12_gram310_run0 := by decide +kernel

private def box12112_12_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram310_run0.bind (run row12112Orientation.signs 13 0x8641869084906198908690528491927190718690928691838063))).map Grid.toRows)
private def box12112_12_gram310_run32 : Option (Grid 12) := box12112_12_gram310_run32Rows.map Grid.ofRows
private theorem box12112_12_gram310_run32_eq : (box12112_12_gram310_run0.bind (run row12112Orientation.signs 13 0x8641869084906198908690528491927190718690928691838063)) = box12112_12_gram310_run32 := by decide +kernel

private theorem box12112_12_gram310_run : box12112_12_gram309_left.bind (run row12112Orientation.signs 45 0x864186908490619890869052849192719071869092869183806386929582508293629052713270329271907192867283863281328690728570639582956286528152653251325032927190717521768372839183538286328132) = box12112_12_gram310_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x864186908490619890869052849192719071869092869183806386929582508293629052713270329271907192867283863281328690728570639582956286528152653251325032927190717521768372839183538286328132 box12112_12_gram310_run0_eq (box12112_12_gram310_run32_eq)

def box12112_12_gram310 : Tree 12 := .close 45 0x864186908490619890869052849192719071869092869183806386929582508293629052713270329271907192867283863281328690728570639582956286528152653251325032927190717521768372839183538286328132
private theorem box12112_12_gram310_checked : box12112_12_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram310_run (by decide +kernel)

private def box12112_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram309_right.bind (run row12112Orientation.signs 26 0xb762763272b1b271b1a5b563b263b372b172b263b372b2767683b263658286326532b165a1947283718353829182518286528132))).map Grid.toRows)
private def box12112_12_gram311_run0 : Option (Grid 12) := box12112_12_gram311_run0Rows.map Grid.ofRows
private theorem box12112_12_gram311_run0_eq : (box12112_12_gram309_right.bind (run row12112Orientation.signs 26 0xb762763272b1b271b1a5b563b263b372b172b263b372b2767683b263658286326532b165a1947283718353829182518286528132)) = box12112_12_gram311_run0 := by decide +kernel

private theorem box12112_12_gram311_run : box12112_12_gram309_right.bind (run row12112Orientation.signs 26 0xb762763272b1b271b1a5b563b263b372b172b263b372b2767683b263658286326532b165a1947283718353829182518286528132) = box12112_12_gram311_run0 :=
  box12112_12_gram311_run0_eq

def box12112_12_gram311 : Tree 12 := .close 26 0xb762763272b1b271b1a5b563b263b372b172b263b372b2767683b263658286326532b165a1947283718353829182518286528132
private theorem box12112_12_gram311_checked : box12112_12_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram311_run (by decide +kernel)

def box12112_12_gram309 : Tree 12 := .split 7 0x7063902176839063936261326032 2 8 (-101493843031803) box12112_12_gram310 box12112_12_gram311
private theorem box12112_12_gram309_checked : box12112_12_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram309_run box12112_12_gram309_left_eq box12112_12_gram309_right_eq box12112_12_gram310_checked box12112_12_gram311_checked

def box12112_12_gram305 : Tree 12 := .split 5 0x92717283863251322130 3 6 (-21694348053361) box12112_12_gram306 box12112_12_gram309
private theorem box12112_12_gram305_checked : box12112_12_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram305_run box12112_12_gram305_left_eq box12112_12_gram305_right_eq box12112_12_gram306_checked box12112_12_gram309_checked

def box12112_12_gram299 : Tree 12 := .split 0 0x0 2 3 (69129316128682) box12112_12_gram300 box12112_12_gram305
private theorem box12112_12_gram299_checked : box12112_12_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram299_run box12112_12_gram299_left_eq box12112_12_gram299_right_eq box12112_12_gram300_checked box12112_12_gram305_checked

private def box12112_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram298_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_12_gram312_run0 : Option (Grid 12) := box12112_12_gram312_run0Rows.map Grid.ofRows
private theorem box12112_12_gram312_run0_eq : (box12112_12_gram298_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_12_gram312_run0 := by decide +kernel

private theorem box12112_12_gram312_run : box12112_12_gram298_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_12_gram312_run0 :=
  box12112_12_gram312_run0_eq

private def box12112_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram312_run0 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram312_left : Option (Grid 12) := box12112_12_gram312_leftRows.map Grid.ofRows
private theorem box12112_12_gram312_left_eq : splitChild? row12112Orientation.signs box12112_12_gram312_run0 0 0 2 3 (69129316128682) false = box12112_12_gram312_left := by decide +kernel

private def box12112_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram312_run0 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram312_right : Option (Grid 12) := box12112_12_gram312_rightRows.map Grid.ofRows
private theorem box12112_12_gram312_right_eq : splitChild? row12112Orientation.signs box12112_12_gram312_run0 0 0 2 3 (69129316128682) true = box12112_12_gram312_right := by decide +kernel

private def box12112_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram312_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_12_gram313_run0 : Option (Grid 12) := box12112_12_gram313_run0Rows.map Grid.ofRows
private theorem box12112_12_gram313_run0_eq : (box12112_12_gram312_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_12_gram313_run0 := by decide +kernel

private theorem box12112_12_gram313_run : box12112_12_gram312_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_12_gram313_run0 :=
  box12112_12_gram313_run0_eq

def box12112_12_gram313 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_12_gram313_checked : box12112_12_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram313_run (by decide +kernel)

private def box12112_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram312_right.bind (run row12112Orientation.signs 32 0xb387b873b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130))).map Grid.toRows)
private def box12112_12_gram314_run0 : Option (Grid 12) := box12112_12_gram314_run0Rows.map Grid.ofRows
private theorem box12112_12_gram314_run0_eq : (box12112_12_gram312_right.bind (run row12112Orientation.signs 32 0xb387b873b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130)) = box12112_12_gram314_run0 := by decide +kernel

private def box12112_12_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram314_run0.bind (run row12112Orientation.signs 7 0xb387b873b387b873b863b387b873))).map Grid.toRows)
private def box12112_12_gram314_run32 : Option (Grid 12) := box12112_12_gram314_run32Rows.map Grid.ofRows
private theorem box12112_12_gram314_run32_eq : (box12112_12_gram314_run0.bind (run row12112Orientation.signs 7 0xb387b873b387b873b863b387b873)) = box12112_12_gram314_run32 := by decide +kernel

private theorem box12112_12_gram314_run : box12112_12_gram312_right.bind (run row12112Orientation.signs 39 0xb387b873b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130) = box12112_12_gram314_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb387b873b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130 box12112_12_gram314_run0_eq (box12112_12_gram314_run32_eq)

private def box12112_12_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram314_run32 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram314_left : Option (Grid 12) := box12112_12_gram314_leftRows.map Grid.ofRows
private theorem box12112_12_gram314_left_eq : splitChild? row12112Orientation.signs box12112_12_gram314_run32 0 0 3 6 (-21694348053361) false = box12112_12_gram314_left := by decide +kernel

private def box12112_12_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram314_run32 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram314_right : Option (Grid 12) := box12112_12_gram314_rightRows.map Grid.ofRows
private theorem box12112_12_gram314_right_eq : splitChild? row12112Orientation.signs box12112_12_gram314_run32 0 0 3 6 (-21694348053361) true = box12112_12_gram314_right := by decide +kernel

private def box12112_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram314_left.bind (run row12112Orientation.signs 31 0xb273b2637263b321b387b1a5a19476b3b873b863b563b2639182b132b3879286b8738673b863b263b38776b3b873b863b387b873b863b387b873b8636532))).map Grid.toRows)
private def box12112_12_gram315_run0 : Option (Grid 12) := box12112_12_gram315_run0Rows.map Grid.ofRows
private theorem box12112_12_gram315_run0_eq : (box12112_12_gram314_left.bind (run row12112Orientation.signs 31 0xb273b2637263b321b387b1a5a19476b3b873b863b563b2639182b132b3879286b8738673b863b263b38776b3b873b863b387b873b863b387b873b8636532)) = box12112_12_gram315_run0 := by decide +kernel

private theorem box12112_12_gram315_run : box12112_12_gram314_left.bind (run row12112Orientation.signs 31 0xb273b2637263b321b387b1a5a19476b3b873b863b563b2639182b132b3879286b8738673b863b263b38776b3b873b863b387b873b863b387b873b8636532) = box12112_12_gram315_run0 :=
  box12112_12_gram315_run0_eq

def box12112_12_gram315 : Tree 12 := .close 31 0xb273b2637263b321b387b1a5a19476b3b873b863b563b2639182b132b3879286b8738673b863b263b38776b3b873b863b387b873b863b387b873b8636532
private theorem box12112_12_gram315_checked : box12112_12_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram315_run (by decide +kernel)

private def box12112_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram314_right.bind (run row12112Orientation.signs 19 0xb1a5a194b56391826532b132b38753869286b8738673b863b26376b3b387b873b86386326532))).map Grid.toRows)
private def box12112_12_gram316_run0 : Option (Grid 12) := box12112_12_gram316_run0Rows.map Grid.ofRows
private theorem box12112_12_gram316_run0_eq : (box12112_12_gram314_right.bind (run row12112Orientation.signs 19 0xb1a5a194b56391826532b132b38753869286b8738673b863b26376b3b387b873b86386326532)) = box12112_12_gram316_run0 := by decide +kernel

private theorem box12112_12_gram316_run : box12112_12_gram314_right.bind (run row12112Orientation.signs 19 0xb1a5a194b56391826532b132b38753869286b8738673b863b26376b3b387b873b86386326532) = box12112_12_gram316_run0 :=
  box12112_12_gram316_run0_eq

def box12112_12_gram316 : Tree 12 := .close 19 0xb1a5a194b56391826532b132b38753869286b8738673b863b26376b3b387b873b86386326532
private theorem box12112_12_gram316_checked : box12112_12_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram316_run (by decide +kernel)

def box12112_12_gram314 : Tree 12 := .split 39 0xb387b873b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130 3 6 (-21694348053361) box12112_12_gram315 box12112_12_gram316
private theorem box12112_12_gram314_checked : box12112_12_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram314_run box12112_12_gram314_left_eq box12112_12_gram314_right_eq box12112_12_gram315_checked box12112_12_gram316_checked

def box12112_12_gram312 : Tree 12 := .split 1 0x8652 2 3 (69129316128682) box12112_12_gram313 box12112_12_gram314
private theorem box12112_12_gram312_checked : box12112_12_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram312_run box12112_12_gram312_left_eq box12112_12_gram312_right_eq box12112_12_gram313_checked box12112_12_gram314_checked

def box12112_12_gram298 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-89861023753828) box12112_12_gram299 box12112_12_gram312
private theorem box12112_12_gram298_checked : box12112_12_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram298_run box12112_12_gram298_left_eq box12112_12_gram298_right_eq box12112_12_gram299_checked box12112_12_gram312_checked

private def box12112_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram297_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_12_gram317_run0 : Option (Grid 12) := box12112_12_gram317_run0Rows.map Grid.ofRows
private theorem box12112_12_gram317_run0_eq : (box12112_12_gram297_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_12_gram317_run0 := by decide +kernel

private theorem box12112_12_gram317_run : box12112_12_gram297_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_12_gram317_run0 :=
  box12112_12_gram317_run0_eq

private def box12112_12_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram317_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram317_left : Option (Grid 12) := box12112_12_gram317_leftRows.map Grid.ofRows
private theorem box12112_12_gram317_left_eq : splitChild? row12112Orientation.signs box12112_12_gram317_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram317_left := by decide +kernel

private def box12112_12_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram317_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram317_right : Option (Grid 12) := box12112_12_gram317_rightRows.map Grid.ofRows
private theorem box12112_12_gram317_right_eq : splitChild? row12112Orientation.signs box12112_12_gram317_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram317_right := by decide +kernel

private theorem box12112_12_gram318_run : box12112_12_gram317_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram317_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram317_left

private def box12112_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram317_left 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram318_left : Option (Grid 12) := box12112_12_gram318_leftRows.map Grid.ofRows
private theorem box12112_12_gram318_left_eq : splitChild? row12112Orientation.signs box12112_12_gram317_left 0 0 2 3 (69129316128682) false = box12112_12_gram318_left := by decide +kernel

private def box12112_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram317_left 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram318_right : Option (Grid 12) := box12112_12_gram318_rightRows.map Grid.ofRows
private theorem box12112_12_gram318_right_eq : splitChild? row12112Orientation.signs box12112_12_gram317_left 0 0 2 3 (69129316128682) true = box12112_12_gram318_right := by decide +kernel

private def box12112_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram318_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873b563b263b83265325132a251b3875386b873b263b8326532b3875386b873b863b263b372b263b3729362b1628632513292717283b26372638652653261322130))).map Grid.toRows)
private def box12112_12_gram319_run0 : Option (Grid 12) := box12112_12_gram319_run0Rows.map Grid.ofRows
private theorem box12112_12_gram319_run0_eq : (box12112_12_gram318_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873b563b263b83265325132a251b3875386b873b263b8326532b3875386b873b863b263b372b263b3729362b1628632513292717283b26372638652653261322130)) = box12112_12_gram319_run0 := by decide +kernel

private def box12112_12_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram319_run0.bind (run row12112Orientation.signs 23 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873))).map Grid.toRows)
private def box12112_12_gram319_run32 : Option (Grid 12) := box12112_12_gram319_run32Rows.map Grid.ofRows
private theorem box12112_12_gram319_run32_eq : (box12112_12_gram319_run0.bind (run row12112Orientation.signs 23 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873)) = box12112_12_gram319_run32 := by decide +kernel

private theorem box12112_12_gram319_run : box12112_12_gram318_left.bind (run row12112Orientation.signs 55 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873b563b263b83265325132a251b3875386b873b263b8326532b3875386b873b863b263b372b263b3729362b1628632513292717283b26372638652653261322130) = box12112_12_gram319_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873b563b263b83265325132a251b3875386b873b263b8326532b3875386b873b863b263b372b263b3729362b1628632513292717283b26372638652653261322130 box12112_12_gram319_run0_eq (box12112_12_gram319_run32_eq)

def box12112_12_gram319 : Tree 12 := .close 55 0xb1a5a1949183b56381526532b13251bab3875386b1a5b873b563b263a152b8326532b132a2b8b3875386a8b5b873b563b263b83265325132a251b3875386b873b263b8326532b3875386b873b863b263b372b263b3729362b1628632513292717283b26372638652653261322130
private theorem box12112_12_gram319_checked : box12112_12_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram319_run (by decide +kernel)

private def box12112_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram318_right.bind (run row12112Orientation.signs 8 0x92717283865265328132513272302130))).map Grid.toRows)
private def box12112_12_gram320_run0 : Option (Grid 12) := box12112_12_gram320_run0Rows.map Grid.ofRows
private theorem box12112_12_gram320_run0_eq : (box12112_12_gram318_right.bind (run row12112Orientation.signs 8 0x92717283865265328132513272302130)) = box12112_12_gram320_run0 := by decide +kernel

private theorem box12112_12_gram320_run : box12112_12_gram318_right.bind (run row12112Orientation.signs 8 0x92717283865265328132513272302130) = box12112_12_gram320_run0 :=
  box12112_12_gram320_run0_eq

private def box12112_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram320_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram320_left : Option (Grid 12) := box12112_12_gram320_leftRows.map Grid.ofRows
private theorem box12112_12_gram320_left_eq : splitChild? row12112Orientation.signs box12112_12_gram320_run0 0 0 3 6 (2293395587369) false = box12112_12_gram320_left := by decide +kernel

private def box12112_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram320_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram320_right : Option (Grid 12) := box12112_12_gram320_rightRows.map Grid.ofRows
private theorem box12112_12_gram320_right_eq : splitChild? row12112Orientation.signs box12112_12_gram320_run0 0 0 3 6 (2293395587369) true = box12112_12_gram320_right := by decide +kernel

private def box12112_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram320_left.bind (run row12112Orientation.signs 16 0x726376838690907190217063b16276839183b263906393628632653261326032))).map Grid.toRows)
private def box12112_12_gram321_run0 : Option (Grid 12) := box12112_12_gram321_run0Rows.map Grid.ofRows
private theorem box12112_12_gram321_run0_eq : (box12112_12_gram320_left.bind (run row12112Orientation.signs 16 0x726376838690907190217063b16276839183b263906393628632653261326032)) = box12112_12_gram321_run0 := by decide +kernel

private theorem box12112_12_gram321_run : box12112_12_gram320_left.bind (run row12112Orientation.signs 16 0x726376838690907190217063b16276839183b263906393628632653261326032) = box12112_12_gram321_run0 :=
  box12112_12_gram321_run0_eq

private def box12112_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram321_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram321_left : Option (Grid 12) := box12112_12_gram321_leftRows.map Grid.ofRows
private theorem box12112_12_gram321_left_eq : splitChild? row12112Orientation.signs box12112_12_gram321_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram321_left := by decide +kernel

private def box12112_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram321_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram321_right : Option (Grid 12) := box12112_12_gram321_rightRows.map Grid.ofRows
private theorem box12112_12_gram321_right_eq : splitChild? row12112Orientation.signs box12112_12_gram321_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram321_right := by decide +kernel

private def box12112_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram321_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab172a152a2b1b1a5b563b2636582b372b1728690b2638063b3728690b263b3729071a194b26391825182b372813271327032b276768372838163806353828632))).map Grid.toRows)
private def box12112_12_gram322_run0 : Option (Grid 12) := box12112_12_gram322_run0Rows.map Grid.ofRows
private theorem box12112_12_gram322_run0_eq : (box12112_12_gram321_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab172a152a2b1b1a5b563b2636582b372b1728690b2638063b3728690b263b3729071a194b26391825182b372813271327032b276768372838163806353828632)) = box12112_12_gram322_run0 := by decide +kernel

private def box12112_12_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram322_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba))).map Grid.toRows)
private def box12112_12_gram322_run32 : Option (Grid 12) := box12112_12_gram322_run32Rows.map Grid.ofRows
private theorem box12112_12_gram322_run32_eq : (box12112_12_gram322_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba)) = box12112_12_gram322_run32 := by decide +kernel

private theorem box12112_12_gram322_run : box12112_12_gram321_left.bind (run row12112Orientation.signs 37 0xb1a5a1949183815251bab172a152a2b1b1a5b563b2636582b372b1728690b2638063b3728690b263b3729071a194b26391825182b372813271327032b276768372838163806353828632) = box12112_12_gram322_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a1949183815251bab172a152a2b1b1a5b563b2636582b372b1728690b2638063b3728690b263b3729071a194b26391825182b372813271327032b276768372838163806353828632 box12112_12_gram322_run0_eq (box12112_12_gram322_run32_eq)

def box12112_12_gram322 : Tree 12 := .close 37 0xb1a5a1949183815251bab172a152a2b1b1a5b563b2636582b372b1728690b2638063b3728690b263b3729071a194b26391825182b372813271327032b276768372838163806353828632
private theorem box12112_12_gram322_checked : box12112_12_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram322_run (by decide +kernel)

private def box12112_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram321_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b372b276a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_12_gram323_run0 : Option (Grid 12) := box12112_12_gram323_run0Rows.map Grid.ofRows
private theorem box12112_12_gram323_run0_eq : (box12112_12_gram321_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b372b276a194768372837183658253829182518286328132)) = box12112_12_gram323_run0 := by decide +kernel

private theorem box12112_12_gram323_run : box12112_12_gram321_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b372b276a194768372837183658253829182518286328132) = box12112_12_gram323_run0 :=
  box12112_12_gram323_run0_eq

def box12112_12_gram323 : Tree 12 := .close 17 0x321021b7b1a5b563b263b372b276a194768372837183658253829182518286328132
private theorem box12112_12_gram323_checked : box12112_12_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram323_run (by decide +kernel)

def box12112_12_gram321 : Tree 12 := .split 16 0x726376838690907190217063b16276839183b263906393628632653261326032 2 8 (-101493843031803) box12112_12_gram322 box12112_12_gram323
private theorem box12112_12_gram321_checked : box12112_12_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram321_run box12112_12_gram321_left_eq box12112_12_gram321_right_eq box12112_12_gram322_checked box12112_12_gram323_checked

private def box12112_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram320_right.bind (run row12112Orientation.signs 13 0x726376838690907170639021768391839362b162906261326032))).map Grid.toRows)
private def box12112_12_gram324_run0 : Option (Grid 12) := box12112_12_gram324_run0Rows.map Grid.ofRows
private theorem box12112_12_gram324_run0_eq : (box12112_12_gram320_right.bind (run row12112Orientation.signs 13 0x726376838690907170639021768391839362b162906261326032)) = box12112_12_gram324_run0 := by decide +kernel

private theorem box12112_12_gram324_run : box12112_12_gram320_right.bind (run row12112Orientation.signs 13 0x726376838690907170639021768391839362b162906261326032) = box12112_12_gram324_run0 :=
  box12112_12_gram324_run0_eq

private def box12112_12_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram324_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram324_left : Option (Grid 12) := box12112_12_gram324_leftRows.map Grid.ofRows
private theorem box12112_12_gram324_left_eq : splitChild? row12112Orientation.signs box12112_12_gram324_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram324_left := by decide +kernel

private def box12112_12_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram324_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram324_right : Option (Grid 12) := box12112_12_gram324_rightRows.map Grid.ofRows
private theorem box12112_12_gram324_right_eq : splitChild? row12112Orientation.signs box12112_12_gram324_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram324_right := by decide +kernel

private def box12112_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram324_left.bind (run row12112Orientation.signs 32 0x219891b69286b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b172a152a2b1b1a5b563b263b372b1729271a194b26391825182b37281327132b2767683728381636582538281528632))).map Grid.toRows)
private def box12112_12_gram325_run0 : Option (Grid 12) := box12112_12_gram325_run0Rows.map Grid.ofRows
private theorem box12112_12_gram325_run0_eq : (box12112_12_gram324_left.bind (run row12112Orientation.signs 32 0x219891b69286b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b172a152a2b1b1a5b563b263b372b1729271a194b26391825182b37281327132b2767683728381636582538281528632)) = box12112_12_gram325_run0 := by decide +kernel

private def box12112_12_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram325_run0.bind (run row12112Orientation.signs 9 0x219891b69286b1a591a486b3b983b873b563))).map Grid.toRows)
private def box12112_12_gram325_run32 : Option (Grid 12) := box12112_12_gram325_run32Rows.map Grid.ofRows
private theorem box12112_12_gram325_run32_eq : (box12112_12_gram325_run0.bind (run row12112Orientation.signs 9 0x219891b69286b1a591a486b3b983b873b563)) = box12112_12_gram325_run32 := by decide +kernel

private theorem box12112_12_gram325_run : box12112_12_gram324_left.bind (run row12112Orientation.signs 41 0x219891b69286b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b172a152a2b1b1a5b563b263b372b1729271a194b26391825182b37281327132b2767683728381636582538281528632) = box12112_12_gram325_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x219891b69286b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b172a152a2b1b1a5b563b263b372b1729271a194b26391825182b37281327132b2767683728381636582538281528632 box12112_12_gram325_run0_eq (box12112_12_gram325_run32_eq)

def box12112_12_gram325 : Tree 12 := .close 41 0x219891b69286b1a591a486b3b983b873b563b372a152a2b1b321b1a5b563b263b372b172a152a2b1b1a5b563b263b372b1729271a194b26391825182b37281327132b2767683728381636582538281528632
private theorem box12112_12_gram325_checked : box12112_12_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram325_run (by decide +kernel)

private def box12112_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram324_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_12_gram326_run0 : Option (Grid 12) := box12112_12_gram326_run0Rows.map Grid.ofRows
private theorem box12112_12_gram326_run0_eq : (box12112_12_gram324_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132)) = box12112_12_gram326_run0 := by decide +kernel

private theorem box12112_12_gram326_run : box12112_12_gram324_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132) = box12112_12_gram326_run0 :=
  box12112_12_gram326_run0_eq

def box12112_12_gram326 : Tree 12 := .close 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132
private theorem box12112_12_gram326_checked : box12112_12_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram324_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram326_run (by decide +kernel)

def box12112_12_gram324 : Tree 12 := .split 13 0x726376838690907170639021768391839362b162906261326032 2 8 (-101493843031803) box12112_12_gram325 box12112_12_gram326
private theorem box12112_12_gram324_checked : box12112_12_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram324_run box12112_12_gram324_left_eq box12112_12_gram324_right_eq box12112_12_gram325_checked box12112_12_gram326_checked

def box12112_12_gram320 : Tree 12 := .split 8 0x92717283865265328132513272302130 3 6 (2293395587369) box12112_12_gram321 box12112_12_gram324
private theorem box12112_12_gram320_checked : box12112_12_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram318_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram320_run box12112_12_gram320_left_eq box12112_12_gram320_right_eq box12112_12_gram321_checked box12112_12_gram324_checked

def box12112_12_gram318 : Tree 12 := .split 0 0x0 2 3 (69129316128682) box12112_12_gram319 box12112_12_gram320
private theorem box12112_12_gram318_checked : box12112_12_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram318_run box12112_12_gram318_left_eq box12112_12_gram318_right_eq box12112_12_gram319_checked box12112_12_gram320_checked

private def box12112_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram317_right.bind (run row12112Orientation.signs 32 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873b563b263b8326532b3875386b873b863b26380636532b387b873b863b3875386b873b8636532b3875386b873b863b376b1657683618286328132658286528152))).map Grid.toRows)
private def box12112_12_gram327_run0 : Option (Grid 12) := box12112_12_gram327_run0Rows.map Grid.ofRows
private theorem box12112_12_gram327_run0_eq : (box12112_12_gram317_right.bind (run row12112Orientation.signs 32 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873b563b263b8326532b3875386b873b863b26380636532b387b873b863b3875386b873b8636532b3875386b873b863b376b1657683618286328132658286528152)) = box12112_12_gram327_run0 := by decide +kernel

private def box12112_12_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram327_run0.bind (run row12112Orientation.signs 32 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873))).map Grid.toRows)
private def box12112_12_gram327_run32 : Option (Grid 12) := box12112_12_gram327_run32Rows.map Grid.ofRows
private theorem box12112_12_gram327_run32_eq : (box12112_12_gram327_run0.bind (run row12112Orientation.signs 32 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873)) = box12112_12_gram327_run32 := by decide +kernel

private def box12112_12_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram327_run32.bind (run row12112Orientation.signs 28 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532))).map Grid.toRows)
private def box12112_12_gram327_run64 : Option (Grid 12) := box12112_12_gram327_run64Rows.map Grid.ofRows
private theorem box12112_12_gram327_run64_eq : (box12112_12_gram327_run32.bind (run row12112Orientation.signs 28 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532)) = box12112_12_gram327_run64 := by decide +kernel

private theorem box12112_12_gram327_run : box12112_12_gram317_right.bind (run row12112Orientation.signs 92 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873b563b263b8326532b3875386b873b863b26380636532b387b873b863b3875386b873b8636532b3875386b873b863b376b1657683618286328132658286528152) = box12112_12_gram327_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873b563b263b8326532b3875386b873b863b26380636532b387b873b863b3875386b873b8636532b3875386b873b863b376b1657683618286328132658286528152 box12112_12_gram327_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873 box12112_12_gram327_run32_eq (box12112_12_gram327_run64_eq))

def box12112_12_gram327 : Tree 12 := .close 92 0x543254814281425184318421432181702130421051ba32b85496538642a586b370b3b873b563b263b0639582658251826082a152b8326532b13281325132708192712130a2b832b8b38753869286a8b591a486b382b3b873b563b2637263806391826082a152b83265325132a2b8b3875386a8b576b3b873b563b263b8326532b3875386b873b863b26380636532b387b873b863b3875386b873b8636532b3875386b873b863b376b1657683618286328132658286528152
private theorem box12112_12_gram327_checked : box12112_12_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram327_run (by decide +kernel)

def box12112_12_gram317 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-89861023753828) box12112_12_gram318 box12112_12_gram327
private theorem box12112_12_gram317_checked : box12112_12_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram317_run box12112_12_gram317_left_eq box12112_12_gram317_right_eq box12112_12_gram318_checked box12112_12_gram327_checked

def box12112_12_gram297 : Tree 12 := .split 1 0x2130 3 6 (-9700476232996) box12112_12_gram298 box12112_12_gram317
private theorem box12112_12_gram297_checked : box12112_12_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram297_run box12112_12_gram297_left_eq box12112_12_gram297_right_eq box12112_12_gram298_checked box12112_12_gram317_checked

def box12112_12_gram291 : Tree 12 := .split 0 0x0 2 3 (52774246781114) box12112_12_gram292 box12112_12_gram297
theorem box12112_12_gram291_checked : box12112_12_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram291_run box12112_12_gram291_left_eq box12112_12_gram291_right_eq box12112_12_gram292_checked box12112_12_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
