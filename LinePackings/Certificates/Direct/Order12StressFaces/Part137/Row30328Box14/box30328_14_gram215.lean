module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_14_gram215_run : box30328_14_gram197_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram197_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram197_right

private def box30328_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram197_right 0 0 0 5 (183382146069542) false).map Grid.toRows)
private def box30328_14_gram215_left : Option (Grid 12) := box30328_14_gram215_leftRows.map Grid.ofRows
private theorem box30328_14_gram215_left_eq : splitChild? row30328Orientation.signs box30328_14_gram197_right 0 0 0 5 (183382146069542) false = box30328_14_gram215_left := by decide +kernel

private def box30328_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram197_right 0 0 0 5 (183382146069542) true).map Grid.toRows)
private def box30328_14_gram215_right : Option (Grid 12) := box30328_14_gram215_rightRows.map Grid.ofRows
private theorem box30328_14_gram215_right_eq : splitChild? row30328Orientation.signs box30328_14_gram197_right 0 0 0 5 (183382146069542) true = box30328_14_gram215_right := by decide +kernel

private def box30328_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram215_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_14_gram216_run0 : Option (Grid 12) := box30328_14_gram216_run0Rows.map Grid.ofRows
private theorem box30328_14_gram216_run0_eq : (box30328_14_gram215_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a051712072b571a5a152b2512150)) = box30328_14_gram216_run0 := by decide +kernel

private theorem box30328_14_gram216_run : box30328_14_gram215_left.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a051712072b571a5a152b2512150) = box30328_14_gram216_run0 :=
  box30328_14_gram216_run0_eq

private def box30328_14_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram216_run0 0 0 0 7 (44323107843746) false).map Grid.toRows)
private def box30328_14_gram216_left : Option (Grid 12) := box30328_14_gram216_leftRows.map Grid.ofRows
private theorem box30328_14_gram216_left_eq : splitChild? row30328Orientation.signs box30328_14_gram216_run0 0 0 0 7 (44323107843746) false = box30328_14_gram216_left := by decide +kernel

private def box30328_14_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram216_run0 0 0 0 7 (44323107843746) true).map Grid.toRows)
private def box30328_14_gram216_right : Option (Grid 12) := box30328_14_gram216_rightRows.map Grid.ofRows
private theorem box30328_14_gram216_right_eq : splitChild? row30328Orientation.signs box30328_14_gram216_run0 0 0 0 7 (44323107843746) true = box30328_14_gram216_right := by decide +kernel

private def box30328_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram216_left.bind (run row30328Orientation.signs 16 0x10b771a5b075a172b052b271217075207120721072b571a5a172b27172a07120))).map Grid.toRows)
private def box30328_14_gram217_run0 : Option (Grid 12) := box30328_14_gram217_run0Rows.map Grid.ofRows
private theorem box30328_14_gram217_run0_eq : (box30328_14_gram216_left.bind (run row30328Orientation.signs 16 0x10b771a5b075a172b052b271217075207120721072b571a5a172b27172a07120)) = box30328_14_gram217_run0 := by decide +kernel

private theorem box30328_14_gram217_run : box30328_14_gram216_left.bind (run row30328Orientation.signs 16 0x10b771a5b075a172b052b271217075207120721072b571a5a172b27172a07120) = box30328_14_gram217_run0 :=
  box30328_14_gram217_run0_eq

def box30328_14_gram217 : Tree 12 := .close 16 0x10b771a5b075a172b052b271217075207120721072b571a5a172b27172a07120
private theorem box30328_14_gram217_checked : box30328_14_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram217_run (by decide +kernel)

private theorem box30328_14_gram218_run : box30328_14_gram216_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram216_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram216_right

private def box30328_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram216_right 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram218_left : Option (Grid 12) := box30328_14_gram218_leftRows.map Grid.ofRows
private theorem box30328_14_gram218_left_eq : splitChild? row30328Orientation.signs box30328_14_gram216_right 0 0 5 7 (-141073294250229) false = box30328_14_gram218_left := by decide +kernel

private def box30328_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram216_right 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram218_right : Option (Grid 12) := box30328_14_gram218_rightRows.map Grid.ofRows
private theorem box30328_14_gram218_right_eq : splitChild? row30328Orientation.signs box30328_14_gram216_right 0 0 5 7 (-141073294250229) true = box30328_14_gram218_right := by decide +kernel

private def box30328_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram218_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b076b071b097a072a090a2a0726072b052b271b071a05121707120721092a672b571a5a672a172b052b271721071a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram219_run0 : Option (Grid 12) := box30328_14_gram219_run0Rows.map Grid.ofRows
private theorem box30328_14_gram219_run0_eq : (box30328_14_gram218_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a6b076b071b097a072a090a2a0726072b052b271b071a05121707120721092a672b571a5a672a172b052b271721071a5a1727120721072b5b2a571a5ba75)) = box30328_14_gram219_run0 := by decide +kernel

private def box30328_14_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram219_run0.bind (run row30328Orientation.signs 3 0x61a9a1729172))).map Grid.toRows)
private def box30328_14_gram219_run32 : Option (Grid 12) := box30328_14_gram219_run32Rows.map Grid.ofRows
private theorem box30328_14_gram219_run32_eq : (box30328_14_gram219_run0.bind (run row30328Orientation.signs 3 0x61a9a1729172)) = box30328_14_gram219_run32 := by decide +kernel

private theorem box30328_14_gram219_run : box30328_14_gram218_left.bind (run row30328Orientation.signs 35 0x61a9a17291726172a6b076b071b097a072a090a2a0726072b052b271b071a05121707120721092a672b571a5a672a172b052b271721071a5a1727120721072b5b2a571a5ba75) = box30328_14_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x61a9a17291726172a6b076b071b097a072a090a2a0726072b052b271b071a05121707120721092a672b571a5a672a172b052b271721071a5a1727120721072b5b2a571a5ba75 box30328_14_gram219_run0_eq (box30328_14_gram219_run32_eq)

def box30328_14_gram219 : Tree 12 := .close 35 0x61a9a17291726172a6b076b071b097a072a090a2a0726072b052b271b071a05121707120721092a672b571a5a672a172b052b271721071a5a1727120721072b5b2a571a5ba75
private theorem box30328_14_gram219_checked : box30328_14_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram219_run (by decide +kernel)

private def box30328_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram218_right.bind (run row30328Orientation.signs 20 0x10b7b0a7b1a571a5a175b075a172b052b2717120721072b571a5a172b2717120721072b571a5ba75))).map Grid.toRows)
private def box30328_14_gram220_run0 : Option (Grid 12) := box30328_14_gram220_run0Rows.map Grid.ofRows
private theorem box30328_14_gram220_run0_eq : (box30328_14_gram218_right.bind (run row30328Orientation.signs 20 0x10b7b0a7b1a571a5a175b075a172b052b2717120721072b571a5a172b2717120721072b571a5ba75)) = box30328_14_gram220_run0 := by decide +kernel

private theorem box30328_14_gram220_run : box30328_14_gram218_right.bind (run row30328Orientation.signs 20 0x10b7b0a7b1a571a5a175b075a172b052b2717120721072b571a5a172b2717120721072b571a5ba75) = box30328_14_gram220_run0 :=
  box30328_14_gram220_run0_eq

def box30328_14_gram220 : Tree 12 := .close 20 0x10b7b0a7b1a571a5a175b075a172b052b2717120721072b571a5a172b2717120721072b571a5ba75
private theorem box30328_14_gram220_checked : box30328_14_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram220_run (by decide +kernel)

def box30328_14_gram218 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram219 box30328_14_gram220
private theorem box30328_14_gram218_checked : box30328_14_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram218_run box30328_14_gram218_left_eq box30328_14_gram218_right_eq box30328_14_gram219_checked box30328_14_gram220_checked

def box30328_14_gram216 : Tree 12 := .split 11 0xa07272a0a07272a0a051712072b571a5a152b2512150 0 7 (44323107843746) box30328_14_gram217 box30328_14_gram218
private theorem box30328_14_gram216_checked : box30328_14_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram216_run box30328_14_gram216_left_eq box30328_14_gram216_right_eq box30328_14_gram217_checked box30328_14_gram218_checked

private def box30328_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram215_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150))).map Grid.toRows)
private def box30328_14_gram221_run0 : Option (Grid 12) := box30328_14_gram221_run0Rows.map Grid.ofRows
private theorem box30328_14_gram221_run0_eq : (box30328_14_gram215_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150)) = box30328_14_gram221_run0 := by decide +kernel

private theorem box30328_14_gram221_run : box30328_14_gram215_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150) = box30328_14_gram221_run0 :=
  box30328_14_gram221_run0_eq

private def box30328_14_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_run0 0 0 0 7 (44323107843746) false).map Grid.toRows)
private def box30328_14_gram221_left : Option (Grid 12) := box30328_14_gram221_leftRows.map Grid.ofRows
private theorem box30328_14_gram221_left_eq : splitChild? row30328Orientation.signs box30328_14_gram221_run0 0 0 0 7 (44323107843746) false = box30328_14_gram221_left := by decide +kernel

private def box30328_14_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_run0 0 0 0 7 (44323107843746) true).map Grid.toRows)
private def box30328_14_gram221_right : Option (Grid 12) := box30328_14_gram221_rightRows.map Grid.ofRows
private theorem box30328_14_gram221_right_eq : splitChild? row30328Orientation.signs box30328_14_gram221_run0 0 0 0 7 (44323107843746) true = box30328_14_gram221_right := by decide +kernel

private theorem box30328_14_gram222_run : box30328_14_gram221_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram221_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram221_left

private def box30328_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_left 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram222_left : Option (Grid 12) := box30328_14_gram222_leftRows.map Grid.ofRows
private theorem box30328_14_gram222_left_eq : splitChild? row30328Orientation.signs box30328_14_gram221_left 0 0 5 7 (-141073294250229) false = box30328_14_gram222_left := by decide +kernel

private def box30328_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_left 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram222_right : Option (Grid 12) := box30328_14_gram222_rightRows.map Grid.ofRows
private theorem box30328_14_gram222_right_eq : splitChild? row30328Orientation.signs box30328_14_gram221_left 0 0 5 7 (-141073294250229) true = box30328_14_gram222_right := by decide +kernel

private def box30328_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram222_left.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b271b0717251a05171b02170712072b571a5a152b052b071b2512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram223_run0 : Option (Grid 12) := box30328_14_gram223_run0Rows.map Grid.ofRows
private theorem box30328_14_gram223_run0_eq : (box30328_14_gram222_left.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b271b0717251a05171b02170712072b571a5a152b052b071b2512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75)) = box30328_14_gram223_run0 := by decide +kernel

private def box30328_14_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram223_run0.bind (run row30328Orientation.signs 13 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170))).map Grid.toRows)
private def box30328_14_gram223_run32 : Option (Grid 12) := box30328_14_gram223_run32Rows.map Grid.ofRows
private theorem box30328_14_gram223_run32_eq : (box30328_14_gram223_run0.bind (run row30328Orientation.signs 13 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170)) = box30328_14_gram223_run32 := by decide +kernel

private theorem box30328_14_gram223_run : box30328_14_gram222_left.bind (run row30328Orientation.signs 45 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b271b0717251a05171b02170712072b571a5a152b052b071b2512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75) = box30328_14_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b271b0717251a05171b02170712072b571a5a152b052b071b2512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75 box30328_14_gram223_run0_eq (box30328_14_gram223_run32_eq)

def box30328_14_gram223 : Tree 12 := .close 45 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217072b571a5a172a072b052b271b0717251a05171b02170712072b571a5a152b052b071b2512170712072b571a5a1b2b2a1217072b5a1b5b2a571a5b0a5ba75
private theorem box30328_14_gram223_checked : box30328_14_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram223_run (by decide +kernel)

private def box30328_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram222_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_14_gram224_run0 : Option (Grid 12) := box30328_14_gram224_run0Rows.map Grid.ofRows
private theorem box30328_14_gram224_run0_eq : (box30328_14_gram222_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5)) = box30328_14_gram224_run0 := by decide +kernel

private theorem box30328_14_gram224_run : box30328_14_gram222_right.bind (run row30328Orientation.signs 13 0x5021217072507150712072b571a5a152b2512170712072b571a5) = box30328_14_gram224_run0 :=
  box30328_14_gram224_run0_eq

def box30328_14_gram224 : Tree 12 := .close 13 0x5021217072507150712072b571a5a152b2512170712072b571a5
private theorem box30328_14_gram224_checked : box30328_14_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram224_run (by decide +kernel)

def box30328_14_gram222 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram223 box30328_14_gram224
private theorem box30328_14_gram222_checked : box30328_14_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram222_run box30328_14_gram222_left_eq box30328_14_gram222_right_eq box30328_14_gram223_checked box30328_14_gram224_checked

private theorem box30328_14_gram225_run : box30328_14_gram221_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram221_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram221_right

private def box30328_14_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_right 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram225_left : Option (Grid 12) := box30328_14_gram225_leftRows.map Grid.ofRows
private theorem box30328_14_gram225_left_eq : splitChild? row30328Orientation.signs box30328_14_gram221_right 0 0 5 7 (-141073294250229) false = box30328_14_gram225_left := by decide +kernel

private def box30328_14_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram221_right 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram225_right : Option (Grid 12) := box30328_14_gram225_rightRows.map Grid.ofRows
private theorem box30328_14_gram225_right_eq : splitChild? row30328Orientation.signs box30328_14_gram221_right 0 0 5 7 (-141073294250229) true = box30328_14_gram225_right := by decide +kernel

private def box30328_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram225_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_14_gram226_run0 : Option (Grid 12) := box30328_14_gram226_run0Rows.map Grid.ofRows
private theorem box30328_14_gram226_run0_eq : (box30328_14_gram225_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_14_gram226_run0 := by decide +kernel

private theorem box30328_14_gram226_run : box30328_14_gram225_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_14_gram226_run0 :=
  box30328_14_gram226_run0_eq

private def box30328_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram226_run0 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram226_left : Option (Grid 12) := box30328_14_gram226_leftRows.map Grid.ofRows
private theorem box30328_14_gram226_left_eq : splitChild? row30328Orientation.signs box30328_14_gram226_run0 0 0 0 5 (194970399255025) false = box30328_14_gram226_left := by decide +kernel

private def box30328_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram226_run0 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram226_right : Option (Grid 12) := box30328_14_gram226_rightRows.map Grid.ofRows
private theorem box30328_14_gram226_right_eq : splitChild? row30328Orientation.signs box30328_14_gram226_run0 0 0 0 5 (194970399255025) true = box30328_14_gram226_right := by decide +kernel

private def box30328_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram226_left.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a172a0726072b052b271b0717120721072b571a5b0a5a1b2b251a0512150))).map Grid.toRows)
private def box30328_14_gram227_run0 : Option (Grid 12) := box30328_14_gram227_run0Rows.map Grid.ofRows
private theorem box30328_14_gram227_run0_eq : (box30328_14_gram226_left.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a172a0726072b052b271b0717120721072b571a5b0a5a1b2b251a0512150)) = box30328_14_gram227_run0 := by decide +kernel

private def box30328_14_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram227_run0.bind (run row30328Orientation.signs 26 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172))).map Grid.toRows)
private def box30328_14_gram227_run32 : Option (Grid 12) := box30328_14_gram227_run32Rows.map Grid.ofRows
private theorem box30328_14_gram227_run32_eq : (box30328_14_gram227_run0.bind (run row30328Orientation.signs 26 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172)) = box30328_14_gram227_run32 := by decide +kernel

private theorem box30328_14_gram227_run : box30328_14_gram226_left.bind (run row30328Orientation.signs 58 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a172a0726072b052b271b0717120721072b571a5b0a5a1b2b251a0512150) = box30328_14_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a172a0726072b052b271b0717120721072b571a5b0a5a1b2b251a0512150 box30328_14_gram227_run0_eq (box30328_14_gram227_run32_eq)

def box30328_14_gram227 : Tree 12 := .close 58 0x631061a963b831b7b1a58673a172917261726072ba21a1b071b072a0a670b3706370b31092a6a2b5876597a2a672657263723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a172a0726072b052b271b0717120721072b571a5b0a5a1b2b251a0512150
private theorem box30328_14_gram227_checked : box30328_14_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram227_run (by decide +kernel)

private def box30328_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram226_right.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520b310b1a56372a1723172a0726072b052b271b071a051ba21a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_14_gram228_run0 : Option (Grid 12) := box30328_14_gram228_run0Rows.map Grid.ofRows
private theorem box30328_14_gram228_run0_eq : (box30328_14_gram226_right.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520b310b1a56372a1723172a0726072b052b271b071a051ba21a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_14_gram228_run0 := by decide +kernel

private def box30328_14_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram228_run0.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520))).map Grid.toRows)
private def box30328_14_gram228_run32 : Option (Grid 12) := box30328_14_gram228_run32Rows.map Grid.ofRows
private theorem box30328_14_gram228_run32_eq : (box30328_14_gram228_run0.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520)) = box30328_14_gram228_run32 := by decide +kernel

private def box30328_14_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram228_run32.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a58765))).map Grid.toRows)
private def box30328_14_gram228_run64 : Option (Grid 12) := box30328_14_gram228_run64Rows.map Grid.ofRows
private theorem box30328_14_gram228_run64_eq : (box30328_14_gram228_run32.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a58765)) = box30328_14_gram228_run64 := by decide +kernel

private def box30328_14_gram228_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram228_run64.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270))).map Grid.toRows)
private def box30328_14_gram228_run96 : Option (Grid 12) := box30328_14_gram228_run96Rows.map Grid.ofRows
private theorem box30328_14_gram228_run96_eq : (box30328_14_gram228_run64.bind (run row30328Orientation.signs 32 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270)) = box30328_14_gram228_run96 := by decide +kernel

private def box30328_14_gram228_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram228_run96.bind (run row30328Orientation.signs 10 0x521021766184867387a281a2a83264318231a821))).map Grid.toRows)
private def box30328_14_gram228_run128 : Option (Grid 12) := box30328_14_gram228_run128Rows.map Grid.ofRows
private theorem box30328_14_gram228_run128_eq : (box30328_14_gram228_run96.bind (run row30328Orientation.signs 10 0x521021766184867387a281a2a83264318231a821)) = box30328_14_gram228_run128 := by decide +kernel

private theorem box30328_14_gram228_run : box30328_14_gram226_right.bind (run row30328Orientation.signs 138 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520b310b1a56372a1723172a0726072b052b271b071a051ba21a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_14_gram228_run128 :=
  run_from_eq row30328Orientation.signs 32 106 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520b310b1a56372a1723172a0726072b052b271b071a051ba21a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_14_gram228_run0_eq (run_from_eq row30328Orientation.signs 32 74 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520 box30328_14_gram228_run32_eq (run_from_eq row30328Orientation.signs 32 42 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a58765 box30328_14_gram228_run64_eq (run_from_eq row30328Orientation.signs 32 10 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270 box30328_14_gram228_run96_eq (box30328_14_gram228_run128_eq))))

def box30328_14_gram228 : Tree 12 := .close 138 0x521021766184867387a281a2a83264318231a82172a06370327031703160873061a963b831b782b680b6a2b5819486738073a853a372a172917281726172a0726072b052b271a051a1b071b072a0a67063703270b310531063b8a8b782b692a6a2b5b1a58765867397a23172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31063b892a6a2b5b1a587658673a6726572a1723172a0726072b052b271b071a051ba21a1b071b072a0a67063703270a2b5b1a58765a0726072b052b271b071a051ba21a1b071b072a06520b310b1a56372a1723172a0726072b052b271b071a051ba21a1b071b03270721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_14_gram228_checked : box30328_14_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram228_run (by decide +kernel)

def box30328_14_gram226 : Tree 12 := .split 1 0xba75 0 5 (194970399255025) box30328_14_gram227 box30328_14_gram228
private theorem box30328_14_gram226_checked : box30328_14_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram226_run box30328_14_gram226_left_eq box30328_14_gram226_right_eq box30328_14_gram227_checked box30328_14_gram228_checked

private def box30328_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram225_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_14_gram229_run0 : Option (Grid 12) := box30328_14_gram229_run0Rows.map Grid.ofRows
private theorem box30328_14_gram229_run0_eq : (box30328_14_gram225_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_14_gram229_run0 := by decide +kernel

private theorem box30328_14_gram229_run : box30328_14_gram225_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_14_gram229_run0 :=
  box30328_14_gram229_run0_eq

private def box30328_14_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram229_run0 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram229_left : Option (Grid 12) := box30328_14_gram229_leftRows.map Grid.ofRows
private theorem box30328_14_gram229_left_eq : splitChild? row30328Orientation.signs box30328_14_gram229_run0 0 0 0 5 (194970399255025) false = box30328_14_gram229_left := by decide +kernel

private def box30328_14_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram229_run0 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram229_right : Option (Grid 12) := box30328_14_gram229_rightRows.map Grid.ofRows
private theorem box30328_14_gram229_right_eq : splitChild? row30328Orientation.signs box30328_14_gram229_run0 0 0 0 5 (194970399255025) true = box30328_14_gram229_right := by decide +kernel

private def box30328_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram229_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b27172a0712072b5a0b571a5a152b251a0512150))).map Grid.toRows)
private def box30328_14_gram230_run0 : Option (Grid 12) := box30328_14_gram230_run0Rows.map Grid.ofRows
private theorem box30328_14_gram230_run0_eq : (box30328_14_gram229_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b27172a0712072b5a0b571a5a152b251a0512150)) = box30328_14_gram230_run0 := by decide +kernel

private theorem box30328_14_gram230_run : box30328_14_gram229_left.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b27172a0712072b5a0b571a5a152b251a0512150) = box30328_14_gram230_run0 :=
  box30328_14_gram230_run0_eq

def box30328_14_gram230 : Tree 12 := .close 16 0x21707250715072b571a5a172b27172a0712072b5a0b571a5a152b251a0512150
private theorem box30328_14_gram230_checked : box30328_14_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram230_run (by decide +kernel)

private def box30328_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram229_right.bind (run row30328Orientation.signs 32 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170b31097a692a6a2b572b563723172a0726072b052b271b071a05187b03270721072b5b1a571a5a175a672a172b271b0717251712072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_14_gram231_run0 : Option (Grid 12) := box30328_14_gram231_run0Rows.map Grid.ofRows
private theorem box30328_14_gram231_run0_eq : (box30328_14_gram229_right.bind (run row30328Orientation.signs 32 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170b31097a692a6a2b572b563723172a0726072b052b271b071a05187b03270721072b5b1a571a5a175a672a172b271b0717251712072b571a5a152b052b2512150)) = box30328_14_gram231_run0 := by decide +kernel

private def box30328_14_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram231_run0.bind (run row30328Orientation.signs 32 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170))).map Grid.toRows)
private def box30328_14_gram231_run32 : Option (Grid 12) := box30328_14_gram231_run32Rows.map Grid.ofRows
private theorem box30328_14_gram231_run32_eq : (box30328_14_gram231_run0.bind (run row30328Orientation.signs 32 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170)) = box30328_14_gram231_run32 := by decide +kernel

private def box30328_14_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram231_run32.bind (run row30328Orientation.signs 13 0x86416431617031607630813061a963b880b681948673a1729172))).map Grid.toRows)
private def box30328_14_gram231_run64 : Option (Grid 12) := box30328_14_gram231_run64Rows.map Grid.ofRows
private theorem box30328_14_gram231_run64_eq : (box30328_14_gram231_run32.bind (run row30328Orientation.signs 13 0x86416431617031607630813061a963b880b681948673a1729172)) = box30328_14_gram231_run64 := by decide +kernel

private theorem box30328_14_gram231_run : box30328_14_gram229_right.bind (run row30328Orientation.signs 77 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170b31097a692a6a2b572b563723172a0726072b052b271b071a05187b03270721072b5b1a571a5a175a672a172b271b0717251712072b571a5a152b052b2512150) = box30328_14_gram231_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170b31097a692a6a2b572b563723172a0726072b052b271b071a05187b03270721072b5b1a571a5a175a672a172b271b0717251712072b571a5a152b052b2512150 box30328_14_gram231_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170 box30328_14_gram231_run32_eq (box30328_14_gram231_run64_eq))

def box30328_14_gram231 : Tree 12 := .close 77 0x86416431617031607630813061a963b880b681948673a1729172607276b171b072a0a670b37063703170b31061a963b831b7b1a58765867397a2a6726572a17291726172a0726072b052b271b071a051a1b071b072a063702170b31097a692a6a2b572b563723172a0726072b052b271b071a05187b03270721072b5b1a571a5a175a672a172b271b0717251712072b571a5a152b052b2512150
private theorem box30328_14_gram231_checked : box30328_14_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram231_run (by decide +kernel)

def box30328_14_gram229 : Tree 12 := .split 1 0xba75 0 5 (194970399255025) box30328_14_gram230 box30328_14_gram231
private theorem box30328_14_gram229_checked : box30328_14_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram225_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram229_run box30328_14_gram229_left_eq box30328_14_gram229_right_eq box30328_14_gram230_checked box30328_14_gram231_checked

def box30328_14_gram225 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram226 box30328_14_gram229
private theorem box30328_14_gram225_checked : box30328_14_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram225_run box30328_14_gram225_left_eq box30328_14_gram225_right_eq box30328_14_gram226_checked box30328_14_gram229_checked

def box30328_14_gram221 : Tree 12 := .split 5 0xa0516120a152b2512150 0 7 (44323107843746) box30328_14_gram222 box30328_14_gram225
private theorem box30328_14_gram221_checked : box30328_14_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram221_run box30328_14_gram221_left_eq box30328_14_gram221_right_eq box30328_14_gram222_checked box30328_14_gram225_checked

def box30328_14_gram215 : Tree 12 := .split 0 0x0 0 5 (183382146069542) box30328_14_gram216 box30328_14_gram221
theorem box30328_14_gram215_checked : box30328_14_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram215_run box30328_14_gram215_left_eq box30328_14_gram215_right_eq box30328_14_gram216_checked box30328_14_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
