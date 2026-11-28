module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram215_run : box30328_15_gram197_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram197_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram197_right

private def box30328_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram197_right 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram215_left : Option (Grid 12) := box30328_15_gram215_leftRows.map Grid.ofRows
private theorem box30328_15_gram215_left_eq : splitChild? row30328Orientation.signs box30328_15_gram197_right 0 0 0 5 (183611521031369) false = box30328_15_gram215_left := by decide +kernel

private def box30328_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram197_right 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram215_right : Option (Grid 12) := box30328_15_gram215_rightRows.map Grid.ofRows
private theorem box30328_15_gram215_right_eq : splitChild? row30328Orientation.signs box30328_15_gram197_right 0 0 0 5 (183611521031369) true = box30328_15_gram215_right := by decide +kernel

private def box30328_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram215_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_15_gram216_run0 : Option (Grid 12) := box30328_15_gram216_run0Rows.map Grid.ofRows
private theorem box30328_15_gram216_run0_eq : (box30328_15_gram215_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150)) = box30328_15_gram216_run0 := by decide +kernel

private theorem box30328_15_gram216_run : box30328_15_gram215_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150) = box30328_15_gram216_run0 :=
  box30328_15_gram216_run0_eq

private def box30328_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram216_run0 0 0 0 7 (44820424855727) false).map Grid.toRows)
private def box30328_15_gram216_left : Option (Grid 12) := box30328_15_gram216_leftRows.map Grid.ofRows
private theorem box30328_15_gram216_left_eq : splitChild? row30328Orientation.signs box30328_15_gram216_run0 0 0 0 7 (44820424855727) false = box30328_15_gram216_left := by decide +kernel

private def box30328_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram216_run0 0 0 0 7 (44820424855727) true).map Grid.toRows)
private def box30328_15_gram216_right : Option (Grid 12) := box30328_15_gram216_rightRows.map Grid.ofRows
private theorem box30328_15_gram216_right_eq : splitChild? row30328Orientation.signs box30328_15_gram216_run0 0 0 0 7 (44820424855727) true = box30328_15_gram216_right := by decide +kernel

private def box30328_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram216_left.bind (run row30328Orientation.signs 14 0x2170725071507520721072b571a5a172b271721071a5a17272a07120))).map Grid.toRows)
private def box30328_15_gram217_run0 : Option (Grid 12) := box30328_15_gram217_run0Rows.map Grid.ofRows
private theorem box30328_15_gram217_run0_eq : (box30328_15_gram216_left.bind (run row30328Orientation.signs 14 0x2170725071507520721072b571a5a172b271721071a5a17272a07120)) = box30328_15_gram217_run0 := by decide +kernel

private theorem box30328_15_gram217_run : box30328_15_gram216_left.bind (run row30328Orientation.signs 14 0x2170725071507520721072b571a5a172b271721071a5a17272a07120) = box30328_15_gram217_run0 :=
  box30328_15_gram217_run0_eq

def box30328_15_gram217 : Tree 12 := .close 14 0x2170725071507520721072b571a5a172b271721071a5a17272a07120
private theorem box30328_15_gram217_checked : box30328_15_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram217_run (by decide +kernel)

private theorem box30328_15_gram218_run : box30328_15_gram216_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram216_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram216_right

private def box30328_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram216_right 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram218_left : Option (Grid 12) := box30328_15_gram218_leftRows.map Grid.ofRows
private theorem box30328_15_gram218_left_eq : splitChild? row30328Orientation.signs box30328_15_gram216_right 0 0 5 7 (-141590663774112) false = box30328_15_gram218_left := by decide +kernel

private def box30328_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram216_right 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram218_right : Option (Grid 12) := box30328_15_gram218_rightRows.map Grid.ofRows
private theorem box30328_15_gram218_right_eq : splitChild? row30328Orientation.signs box30328_15_gram216_right 0 0 5 7 (-141590663774112) true = box30328_15_gram218_right := by decide +kernel

private def box30328_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram218_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b572b571a590a2a672a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a0517210a1b771a5712072b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram219_run0 : Option (Grid 12) := box30328_15_gram219_run0Rows.map Grid.ofRows
private theorem box30328_15_gram219_run0_eq : (box30328_15_gram218_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b572b571a590a2a672a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a0517210a1b771a5712072b5a1b5b2a5b0a5ba75)) = box30328_15_gram219_run0 := by decide +kernel

private def box30328_15_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram219_run0.bind (run row30328Orientation.signs 14 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b5))).map Grid.toRows)
private def box30328_15_gram219_run32 : Option (Grid 12) := box30328_15_gram219_run32Rows.map Grid.ofRows
private theorem box30328_15_gram219_run32_eq : (box30328_15_gram219_run0.bind (run row30328Orientation.signs 14 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b5)) = box30328_15_gram219_run32 := by decide +kernel

private theorem box30328_15_gram219_run : box30328_15_gram218_left.bind (run row30328Orientation.signs 46 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b572b571a590a2a672a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a0517210a1b771a5712072b5a1b5b2a5b0a5ba75) = box30328_15_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b572b571a590a2a672a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a0517210a1b771a5712072b5a1b5b2a5b0a5ba75 box30328_15_gram219_run0_eq (box30328_15_gram219_run32_eq)

def box30328_15_gram219 : Tree 12 := .close 46 0x61a9a672a17291726172a6b076b071b097a072a0ba70217092a6a2b572b571a590a2a672a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a0517210a1b771a5712072b5a1b5b2a5b0a5ba75
private theorem box30328_15_gram219_checked : box30328_15_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram219_run (by decide +kernel)

private def box30328_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram218_right.bind (run row30328Orientation.signs 20 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram220_run0 : Option (Grid 12) := box30328_15_gram220_run0Rows.map Grid.ofRows
private theorem box30328_15_gram220_run0_eq : (box30328_15_gram218_right.bind (run row30328Orientation.signs 20 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_15_gram220_run0 := by decide +kernel

private theorem box30328_15_gram220_run : box30328_15_gram218_right.bind (run row30328Orientation.signs 20 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5a172b2717120721072b5b2a571a5ba75) = box30328_15_gram220_run0 :=
  box30328_15_gram220_run0_eq

def box30328_15_gram220 : Tree 12 := .close 20 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_15_gram220_checked : box30328_15_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram220_run (by decide +kernel)

def box30328_15_gram218 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram219 box30328_15_gram220
private theorem box30328_15_gram218_checked : box30328_15_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram218_run box30328_15_gram218_left_eq box30328_15_gram218_right_eq box30328_15_gram219_checked box30328_15_gram220_checked

def box30328_15_gram216 : Tree 12 := .split 8 0x72a0a051712072b571a5a152b2512150 0 7 (44820424855727) box30328_15_gram217 box30328_15_gram218
private theorem box30328_15_gram216_checked : box30328_15_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram216_run box30328_15_gram216_left_eq box30328_15_gram216_right_eq box30328_15_gram217_checked box30328_15_gram218_checked

private def box30328_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram215_right.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_15_gram221_run0 : Option (Grid 12) := box30328_15_gram221_run0Rows.map Grid.ofRows
private theorem box30328_15_gram221_run0_eq : (box30328_15_gram215_right.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_15_gram221_run0 := by decide +kernel

private theorem box30328_15_gram221_run : box30328_15_gram215_right.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_15_gram221_run0 :=
  box30328_15_gram221_run0_eq

private def box30328_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram221_run0 0 0 0 7 (44820424855727) false).map Grid.toRows)
private def box30328_15_gram221_left : Option (Grid 12) := box30328_15_gram221_leftRows.map Grid.ofRows
private theorem box30328_15_gram221_left_eq : splitChild? row30328Orientation.signs box30328_15_gram221_run0 0 0 0 7 (44820424855727) false = box30328_15_gram221_left := by decide +kernel

private def box30328_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram221_run0 0 0 0 7 (44820424855727) true).map Grid.toRows)
private def box30328_15_gram221_right : Option (Grid 12) := box30328_15_gram221_rightRows.map Grid.ofRows
private theorem box30328_15_gram221_right_eq : splitChild? row30328Orientation.signs box30328_15_gram221_run0 0 0 0 7 (44820424855727) true = box30328_15_gram221_right := by decide +kernel

private def box30328_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram221_left.bind (run row30328Orientation.signs 5 0xb062607272a0a07272a0))).map Grid.toRows)
private def box30328_15_gram222_run0 : Option (Grid 12) := box30328_15_gram222_run0Rows.map Grid.ofRows
private theorem box30328_15_gram222_run0_eq : (box30328_15_gram221_left.bind (run row30328Orientation.signs 5 0xb062607272a0a07272a0)) = box30328_15_gram222_run0 := by decide +kernel

private theorem box30328_15_gram222_run : box30328_15_gram221_left.bind (run row30328Orientation.signs 5 0xb062607272a0a07272a0) = box30328_15_gram222_run0 :=
  box30328_15_gram222_run0_eq

private def box30328_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram222_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram222_left : Option (Grid 12) := box30328_15_gram222_leftRows.map Grid.ofRows
private theorem box30328_15_gram222_left_eq : splitChild? row30328Orientation.signs box30328_15_gram222_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram222_left := by decide +kernel

private def box30328_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram222_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram222_right : Option (Grid 12) := box30328_15_gram222_rightRows.map Grid.ofRows
private theorem box30328_15_gram222_right_eq : splitChild? row30328Orientation.signs box30328_15_gram222_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram222_right := by decide +kernel

private def box30328_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram222_left.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b170217072b571a5a172b052b271b07172a02170712072b571a5a072a152b251a051a1b0217072b571a5a1b2a072b2a1b071a0512170712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram223_run0 : Option (Grid 12) := box30328_15_gram223_run0Rows.map Grid.ofRows
private theorem box30328_15_gram223_run0_eq : (box30328_15_gram222_left.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b170217072b571a5a172b052b271b07172a02170712072b571a5a072a152b251a051a1b0217072b571a5a1b2a072b2a1b071a0512170712072b5a1b5b2a571a5b0a5ba75)) = box30328_15_gram223_run0 := by decide +kernel

private def box30328_15_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram223_run0.bind (run row30328Orientation.signs 21 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b1702170))).map Grid.toRows)
private def box30328_15_gram223_run32 : Option (Grid 12) := box30328_15_gram223_run32Rows.map Grid.ofRows
private theorem box30328_15_gram223_run32_eq : (box30328_15_gram223_run0.bind (run row30328Orientation.signs 21 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b1702170)) = box30328_15_gram223_run32 := by decide +kernel

private theorem box30328_15_gram223_run : box30328_15_gram222_left.bind (run row30328Orientation.signs 53 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b170217072b571a5a172b052b271b07172a02170712072b571a5a072a152b251a051a1b0217072b571a5a1b2a072b2a1b071a0512170712072b5a1b5b2a571a5b0a5ba75) = box30328_15_gram223_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b170217072b571a5a172b052b271b07172a02170712072b571a5a072a152b251a051a1b0217072b571a5a1b2a072b2a1b071a0512170712072b5a1b5b2a571a5b0a5ba75 box30328_15_gram223_run0_eq (box30328_15_gram223_run32_eq)

def box30328_15_gram223 : Tree 12 := .close 53 0x72b172a1a1b071b0b2a0ba70b1702150ba10a072b052a2b1b271b0717251a0515021a1b071b0b170217072b571a5a172b052b271b07172a02170712072b571a5a072a152b251a051a1b0217072b571a5a1b2a072b2a1b071a0512170712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_15_gram223_checked : box30328_15_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram223_run (by decide +kernel)

private def box30328_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram222_right.bind (run row30328Orientation.signs 11 0x50212170725072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_15_gram224_run0 : Option (Grid 12) := box30328_15_gram224_run0Rows.map Grid.ofRows
private theorem box30328_15_gram224_run0_eq : (box30328_15_gram222_right.bind (run row30328Orientation.signs 11 0x50212170725072b571a5a152b2512170712072b571a5)) = box30328_15_gram224_run0 := by decide +kernel

private theorem box30328_15_gram224_run : box30328_15_gram222_right.bind (run row30328Orientation.signs 11 0x50212170725072b571a5a152b2512170712072b571a5) = box30328_15_gram224_run0 :=
  box30328_15_gram224_run0_eq

def box30328_15_gram224 : Tree 12 := .close 11 0x50212170725072b571a5a152b2512170712072b571a5
private theorem box30328_15_gram224_checked : box30328_15_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram224_run (by decide +kernel)

def box30328_15_gram222 : Tree 12 := .split 5 0xb062607272a0a07272a0 5 7 (-141590663774112) box30328_15_gram223 box30328_15_gram224
private theorem box30328_15_gram222_checked : box30328_15_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram222_run box30328_15_gram222_left_eq box30328_15_gram222_right_eq box30328_15_gram223_checked box30328_15_gram224_checked

private theorem box30328_15_gram225_run : box30328_15_gram221_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram221_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram221_right

private def box30328_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram221_right 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram225_left : Option (Grid 12) := box30328_15_gram225_leftRows.map Grid.ofRows
private theorem box30328_15_gram225_left_eq : splitChild? row30328Orientation.signs box30328_15_gram221_right 0 0 5 7 (-141590663774112) false = box30328_15_gram225_left := by decide +kernel

private def box30328_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram221_right 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram225_right : Option (Grid 12) := box30328_15_gram225_rightRows.map Grid.ofRows
private theorem box30328_15_gram225_right_eq : splitChild? row30328Orientation.signs box30328_15_gram221_right 0 0 5 7 (-141590663774112) true = box30328_15_gram225_right := by decide +kernel

private def box30328_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram225_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_15_gram226_run0 : Option (Grid 12) := box30328_15_gram226_run0Rows.map Grid.ofRows
private theorem box30328_15_gram226_run0_eq : (box30328_15_gram225_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_15_gram226_run0 := by decide +kernel

private theorem box30328_15_gram226_run : box30328_15_gram225_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_15_gram226_run0 :=
  box30328_15_gram226_run0_eq

private def box30328_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram226_run0 0 0 0 5 (195177445712672) false).map Grid.toRows)
private def box30328_15_gram226_left : Option (Grid 12) := box30328_15_gram226_leftRows.map Grid.ofRows
private theorem box30328_15_gram226_left_eq : splitChild? row30328Orientation.signs box30328_15_gram226_run0 0 0 0 5 (195177445712672) false = box30328_15_gram226_left := by decide +kernel

private def box30328_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram226_run0 0 0 0 5 (195177445712672) true).map Grid.toRows)
private def box30328_15_gram226_right : Option (Grid 12) := box30328_15_gram226_rightRows.map Grid.ofRows
private theorem box30328_15_gram226_right_eq : splitChild? row30328Orientation.signs box30328_15_gram226_run0 0 0 0 5 (195177445712672) true = box30328_15_gram226_right := by decide +kernel

private def box30328_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram226_left.bind (run row30328Orientation.signs 32 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a672a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150))).map Grid.toRows)
private def box30328_15_gram227_run0 : Option (Grid 12) := box30328_15_gram227_run0Rows.map Grid.ofRows
private theorem box30328_15_gram227_run0_eq : (box30328_15_gram226_left.bind (run row30328Orientation.signs 32 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a672a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150)) = box30328_15_gram227_run0 := by decide +kernel

private def box30328_15_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram227_run0.bind (run row30328Orientation.signs 32 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a072))).map Grid.toRows)
private def box30328_15_gram227_run32 : Option (Grid 12) := box30328_15_gram227_run32Rows.map Grid.ofRows
private theorem box30328_15_gram227_run32_eq : (box30328_15_gram227_run0.bind (run row30328Orientation.signs 32 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a072)) = box30328_15_gram227_run32 := by decide +kernel

private def box30328_15_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram227_run32.bind (run row30328Orientation.signs 4 0x7261723132a07160))).map Grid.toRows)
private def box30328_15_gram227_run64 : Option (Grid 12) := box30328_15_gram227_run64Rows.map Grid.ofRows
private theorem box30328_15_gram227_run64_eq : (box30328_15_gram227_run32.bind (run row30328Orientation.signs 4 0x7261723132a07160)) = box30328_15_gram227_run64 := by decide +kernel

private theorem box30328_15_gram227_run : box30328_15_gram226_left.bind (run row30328Orientation.signs 68 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a672a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150) = box30328_15_gram227_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a672a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150 box30328_15_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a072 box30328_15_gram227_run32_eq (box30328_15_gram227_run64_eq))

def box30328_15_gram227 : Tree 12 := .close 68 0x7261723132a071603160763061a963b831b78673a672a372a172917261726072a051a1b071b061b072a032a0a670b3706370b310a2b5b1a5876597a26572a3726372a1723172a0726072b052b271b071a051a1b071b03270b17021706520721092a6a2b572b571a5a672a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2512150
private theorem box30328_15_gram227_checked : box30328_15_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram227_run (by decide +kernel)

private def box30328_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram226_right.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a072a06520a2b56072b052b271b071a051ba21a1b071b06372a072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_15_gram228_run0 : Option (Grid 12) := box30328_15_gram228_run0Rows.map Grid.ofRows
private theorem box30328_15_gram228_run0_eq : (box30328_15_gram226_right.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a072a06520a2b56072b052b271b071a051ba21a1b071b06372a072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5a152b052b2512150)) = box30328_15_gram228_run0 := by decide +kernel

private def box30328_15_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram228_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a0))).map Grid.toRows)
private def box30328_15_gram228_run32 : Option (Grid 12) := box30328_15_gram228_run32Rows.map Grid.ofRows
private theorem box30328_15_gram228_run32_eq : (box30328_15_gram228_run0.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a0)) = box30328_15_gram228_run32 := by decide +kernel

private def box30328_15_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram228_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_15_gram228_run64 : Option (Grid 12) := box30328_15_gram228_run64Rows.map Grid.ofRows
private theorem box30328_15_gram228_run64_eq : (box30328_15_gram228_run32.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b0)) = box30328_15_gram228_run64 := by decide +kernel

private def box30328_15_gram228_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram228_run64.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a587658673))).map Grid.toRows)
private def box30328_15_gram228_run96 : Option (Grid 12) := box30328_15_gram228_run96Rows.map Grid.ofRows
private theorem box30328_15_gram228_run96_eq : (box30328_15_gram228_run64.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a587658673)) = box30328_15_gram228_run96 := by decide +kernel

private def box30328_15_gram228_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram228_run96.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073))).map Grid.toRows)
private def box30328_15_gram228_run128 : Option (Grid 12) := box30328_15_gram228_run128Rows.map Grid.ofRows
private theorem box30328_15_gram228_run128_eq : (box30328_15_gram228_run96.bind (run row30328Orientation.signs 32 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073)) = box30328_15_gram228_run128 := by decide +kernel

private def box30328_15_gram228_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram228_run128.bind (run row30328Orientation.signs 20 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b58194))).map Grid.toRows)
private def box30328_15_gram228_run160 : Option (Grid 12) := box30328_15_gram228_run160Rows.map Grid.ofRows
private theorem box30328_15_gram228_run160_eq : (box30328_15_gram228_run128.bind (run row30328Orientation.signs 20 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b58194)) = box30328_15_gram228_run160 := by decide +kernel

private theorem box30328_15_gram228_run : box30328_15_gram226_right.bind (run row30328Orientation.signs 180 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a072a06520a2b56072b052b271b071a051ba21a1b071b06372a072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5a152b052b2512150) = box30328_15_gram228_run160 :=
  run_from_eq row30328Orientation.signs 32 148 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a072a06520a2b56072b052b271b071a051ba21a1b071b06372a072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5a152b052b2512150 box30328_15_gram228_run0_eq (run_from_eq row30328Orientation.signs 32 116 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a0 box30328_15_gram228_run32_eq (run_from_eq row30328Orientation.signs 32 84 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b0 box30328_15_gram228_run64_eq (run_from_eq row30328Orientation.signs 32 52 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a587658673 box30328_15_gram228_run96_eq (run_from_eq row30328Orientation.signs 32 20 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073 box30328_15_gram228_run128_eq (box30328_15_gram228_run160_eq)))))

def box30328_15_gram228 : Tree 12 := .close 180 0x807387a280a2a892a872987287329271a0519841a82182a072a087308130321082b692a6a2b581948673807397a287a280a2a1729172a072a832b271a051ba21a82171b082a072a0a670637032703170316061a963b831b782b680b692a6a2b5b1a5819486738073a85397a2a672a372a172917281726172a0726072b052b271b071a051ba2171b072a0a67063703270b310531061a963b8a8b731b782b692a6a2b5b1a58765867397a2a17291726072b052b271b071a05171b072a0a67063706520b31063b892a6a2b5b1a58765867397a2a1723172a0726072b052b271b071a051ba21a1b071b072a0a670637032706520b31092a6a2b5b1a587656072b052b271b071a051ba21a1b071b072a0b1a5a6726572a1723172a072b052b071a051ba21a1b071b0b2a072a06520a2b56072b052b271b071a051ba21a1b071b06372a072b052b271b071a05132707120721072b571a5a172b2717120721072b571a5a152b052b2512150
private theorem box30328_15_gram228_checked : box30328_15_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram228_run (by decide +kernel)

def box30328_15_gram226 : Tree 12 := .split 1 0xba75 0 5 (195177445712672) box30328_15_gram227 box30328_15_gram228
private theorem box30328_15_gram226_checked : box30328_15_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram226_run box30328_15_gram226_left_eq box30328_15_gram226_right_eq box30328_15_gram227_checked box30328_15_gram228_checked

private def box30328_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram225_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_15_gram229_run0 : Option (Grid 12) := box30328_15_gram229_run0Rows.map Grid.ofRows
private theorem box30328_15_gram229_run0_eq : (box30328_15_gram225_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_15_gram229_run0 := by decide +kernel

private theorem box30328_15_gram229_run : box30328_15_gram225_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_15_gram229_run0 :=
  box30328_15_gram229_run0_eq

private def box30328_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram229_run0 0 0 0 5 (195177445712672) false).map Grid.toRows)
private def box30328_15_gram229_left : Option (Grid 12) := box30328_15_gram229_leftRows.map Grid.ofRows
private theorem box30328_15_gram229_left_eq : splitChild? row30328Orientation.signs box30328_15_gram229_run0 0 0 0 5 (195177445712672) false = box30328_15_gram229_left := by decide +kernel

private def box30328_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram229_run0 0 0 0 5 (195177445712672) true).map Grid.toRows)
private def box30328_15_gram229_right : Option (Grid 12) := box30328_15_gram229_rightRows.map Grid.ofRows
private theorem box30328_15_gram229_right_eq : splitChild? row30328Orientation.signs box30328_15_gram229_run0 0 0 0 5 (195177445712672) true = box30328_15_gram229_right := by decide +kernel

private def box30328_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram229_left.bind (run row30328Orientation.signs 18 0xb052b271b07171507210b1a571a5a175a17272a07120a0b772b571a5b052b251a0512150))).map Grid.toRows)
private def box30328_15_gram230_run0 : Option (Grid 12) := box30328_15_gram230_run0Rows.map Grid.ofRows
private theorem box30328_15_gram230_run0_eq : (box30328_15_gram229_left.bind (run row30328Orientation.signs 18 0xb052b271b07171507210b1a571a5a175a17272a07120a0b772b571a5b052b251a0512150)) = box30328_15_gram230_run0 := by decide +kernel

private theorem box30328_15_gram230_run : box30328_15_gram229_left.bind (run row30328Orientation.signs 18 0xb052b271b07171507210b1a571a5a175a17272a07120a0b772b571a5b052b251a0512150) = box30328_15_gram230_run0 :=
  box30328_15_gram230_run0_eq

def box30328_15_gram230 : Tree 12 := .close 18 0xb052b271b07171507210b1a571a5a175a17272a07120a0b772b571a5b052b251a0512150
private theorem box30328_15_gram230_checked : box30328_15_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram230_run (by decide +kernel)

private def box30328_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram229_right.bind (run row30328Orientation.signs 32 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327021707120721072b5b1a571a5a175a172b052b2717251712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_15_gram231_run0 : Option (Grid 12) := box30328_15_gram231_run0Rows.map Grid.ofRows
private theorem box30328_15_gram231_run0_eq : (box30328_15_gram229_right.bind (run row30328Orientation.signs 32 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327021707120721072b5b1a571a5a175a172b052b2717251712072b571a5a152b2512150)) = box30328_15_gram231_run0 := by decide +kernel

private def box30328_15_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram231_run0.bind (run row30328Orientation.signs 32 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5))).map Grid.toRows)
private def box30328_15_gram231_run32 : Option (Grid 12) := box30328_15_gram231_run32Rows.map Grid.ofRows
private theorem box30328_15_gram231_run32_eq : (box30328_15_gram231_run0.bind (run row30328Orientation.signs 32 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5)) = box30328_15_gram231_run32 := by decide +kernel

private def box30328_15_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram231_run32.bind (run row30328Orientation.signs 17 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b6876581948673))).map Grid.toRows)
private def box30328_15_gram231_run64 : Option (Grid 12) := box30328_15_gram231_run64Rows.map Grid.ofRows
private theorem box30328_15_gram231_run64_eq : (box30328_15_gram231_run32.bind (run row30328Orientation.signs 17 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b6876581948673)) = box30328_15_gram231_run64 := by decide +kernel

private theorem box30328_15_gram231_run : box30328_15_gram229_right.bind (run row30328Orientation.signs 81 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327021707120721072b5b1a571a5a175a172b052b2717251712072b571a5a152b2512150) = box30328_15_gram231_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327021707120721072b5b1a571a5a175a172b052b2717251712072b571a5a152b2512150 box30328_15_gram231_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5 box30328_15_gram231_run32_eq (box30328_15_gram231_run64_eq))

def box30328_15_gram231 : Tree 12 := .close 81 0x807380a2a87287528732a051a82182a072a032a08730a8b782b680b687658194867380736572a372a1729172a072a05171b072a06370327063b8a2b58765867397a26572a172a0726072b052b271b071a05171b072a063702170b31092a6a2b572b5b1a5b275a1758765a672657263723172a0726072b052b271b071a051327021707120721072b5b1a571a5a175a172b052b2717251712072b571a5a152b2512150
private theorem box30328_15_gram231_checked : box30328_15_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram231_run (by decide +kernel)

def box30328_15_gram229 : Tree 12 := .split 1 0xba75 0 5 (195177445712672) box30328_15_gram230 box30328_15_gram231
private theorem box30328_15_gram229_checked : box30328_15_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram225_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram229_run box30328_15_gram229_left_eq box30328_15_gram229_right_eq box30328_15_gram230_checked box30328_15_gram231_checked

def box30328_15_gram225 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram226 box30328_15_gram229
private theorem box30328_15_gram225_checked : box30328_15_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram225_run box30328_15_gram225_left_eq box30328_15_gram225_right_eq box30328_15_gram226_checked box30328_15_gram229_checked

def box30328_15_gram221 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (44820424855727) box30328_15_gram222 box30328_15_gram225
private theorem box30328_15_gram221_checked : box30328_15_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram221_run box30328_15_gram221_left_eq box30328_15_gram221_right_eq box30328_15_gram222_checked box30328_15_gram225_checked

def box30328_15_gram215 : Tree 12 := .split 0 0x0 0 5 (183611521031369) box30328_15_gram216 box30328_15_gram221
theorem box30328_15_gram215_checked : box30328_15_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram215_run box30328_15_gram215_left_eq box30328_15_gram215_right_eq box30328_15_gram216_checked box30328_15_gram221_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
