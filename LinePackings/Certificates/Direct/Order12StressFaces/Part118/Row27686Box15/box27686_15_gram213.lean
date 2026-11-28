module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram213_run : box27686_15_gram212_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram212_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram212_left

private def box27686_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram212_left 0 0 1 7 (-67952274218334) false).map Grid.toRows)
private def box27686_15_gram213_left : Option (Grid 12) := box27686_15_gram213_leftRows.map Grid.ofRows
private theorem box27686_15_gram213_left_eq : splitChild? row27686Orientation.signs box27686_15_gram212_left 0 0 1 7 (-67952274218334) false = box27686_15_gram213_left := by decide +kernel

private def box27686_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram212_left 0 0 1 7 (-67952274218334) true).map Grid.toRows)
private def box27686_15_gram213_right : Option (Grid 12) := box27686_15_gram213_rightRows.map Grid.ofRows
private theorem box27686_15_gram213_right_eq : splitChild? row27686Orientation.signs box27686_15_gram212_left 0 0 1 7 (-67952274218334) true = box27686_15_gram213_right := by decide +kernel

private theorem box27686_15_gram214_run : box27686_15_gram213_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram213_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram213_left

private def box27686_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram213_left 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram214_left : Option (Grid 12) := box27686_15_gram214_leftRows.map Grid.ofRows
private theorem box27686_15_gram214_left_eq : splitChild? row27686Orientation.signs box27686_15_gram213_left 0 0 1 10 (67952274218334) false = box27686_15_gram214_left := by decide +kernel

private def box27686_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram213_left 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram214_right : Option (Grid 12) := box27686_15_gram214_rightRows.map Grid.ofRows
private theorem box27686_15_gram214_right_eq : splitChild? row27686Orientation.signs box27686_15_gram213_left 0 0 1 10 (67952274218334) true = box27686_15_gram214_right := by decide +kernel

private def box27686_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram214_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram215_run0 : Option (Grid 12) := box27686_15_gram215_run0Rows.map Grid.ofRows
private theorem box27686_15_gram215_run0_eq : (box27686_15_gram214_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram215_run0 := by decide +kernel

private theorem box27686_15_gram215_run : box27686_15_gram214_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram215_run0 :=
  box27686_15_gram215_run0_eq

private def box27686_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram215_run0 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram215_left : Option (Grid 12) := box27686_15_gram215_leftRows.map Grid.ofRows
private theorem box27686_15_gram215_left_eq : splitChild? row27686Orientation.signs box27686_15_gram215_run0 0 0 3 7 (-56193265633395) false = box27686_15_gram215_left := by decide +kernel

private def box27686_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram215_run0 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram215_right : Option (Grid 12) := box27686_15_gram215_rightRows.map Grid.ofRows
private theorem box27686_15_gram215_right_eq : splitChild? row27686Orientation.signs box27686_15_gram215_run0 0 0 3 7 (-56193265633395) true = box27686_15_gram215_right := by decide +kernel

private def box27686_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram215_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031))).map Grid.toRows)
private def box27686_15_gram216_run0 : Option (Grid 12) := box27686_15_gram216_run0Rows.map Grid.ofRows
private theorem box27686_15_gram216_run0_eq : (box27686_15_gram215_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031)) = box27686_15_gram216_run0 := by decide +kernel

private theorem box27686_15_gram216_run : box27686_15_gram215_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031) = box27686_15_gram216_run0 :=
  box27686_15_gram216_run0_eq

private def box27686_15_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram216_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram216_left : Option (Grid 12) := box27686_15_gram216_leftRows.map Grid.ofRows
private theorem box27686_15_gram216_left_eq : splitChild? row27686Orientation.signs box27686_15_gram216_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram216_left := by decide +kernel

private def box27686_15_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram216_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram216_right : Option (Grid 12) := box27686_15_gram216_rightRows.map Grid.ofRows
private theorem box27686_15_gram216_right_eq : splitChild? row27686Orientation.signs box27686_15_gram216_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram216_right := by decide +kernel

private def box27686_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram216_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341))).map Grid.toRows)
private def box27686_15_gram217_run0 : Option (Grid 12) := box27686_15_gram217_run0Rows.map Grid.ofRows
private theorem box27686_15_gram217_run0_eq : (box27686_15_gram216_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341)) = box27686_15_gram217_run0 := by decide +kernel

private theorem box27686_15_gram217_run : box27686_15_gram216_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341) = box27686_15_gram217_run0 :=
  box27686_15_gram217_run0_eq

def box27686_15_gram217 : Tree 12 := .close 10 0xa053a04350434381a47184715471a37143717341
private theorem box27686_15_gram217_checked : box27686_15_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram216_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram217_run (by decide +kernel)

private def box27686_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram216_right.bind (run row27686Orientation.signs 6 0x734143a7a38787a1a4717341))).map Grid.toRows)
private def box27686_15_gram218_run0 : Option (Grid 12) := box27686_15_gram218_run0Rows.map Grid.ofRows
private theorem box27686_15_gram218_run0_eq : (box27686_15_gram216_right.bind (run row27686Orientation.signs 6 0x734143a7a38787a1a4717341)) = box27686_15_gram218_run0 := by decide +kernel

private theorem box27686_15_gram218_run : box27686_15_gram216_right.bind (run row27686Orientation.signs 6 0x734143a7a38787a1a4717341) = box27686_15_gram218_run0 :=
  box27686_15_gram218_run0_eq

def box27686_15_gram218 : Tree 12 := .close 6 0x734143a7a38787a1a4717341
private theorem box27686_15_gram218_checked : box27686_15_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram216_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram218_run (by decide +kernel)

def box27686_15_gram216 : Tree 12 := .split 6 0x84a7a387a07387a187317031 1 7 (-91084123580941) box27686_15_gram217 box27686_15_gram218
private theorem box27686_15_gram216_checked : box27686_15_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram215_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram216_run box27686_15_gram216_left_eq box27686_15_gram216_right_eq box27686_15_gram217_checked box27686_15_gram218_checked

private theorem box27686_15_gram219_run : box27686_15_gram215_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram215_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram215_right

private def box27686_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram215_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram219_left : Option (Grid 12) := box27686_15_gram219_leftRows.map Grid.ofRows
private theorem box27686_15_gram219_left_eq : splitChild? row27686Orientation.signs box27686_15_gram215_right 0 0 1 7 (-91084123580941) false = box27686_15_gram219_left := by decide +kernel

private def box27686_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram215_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram219_right : Option (Grid 12) := box27686_15_gram219_rightRows.map Grid.ofRows
private theorem box27686_15_gram219_right_eq : splitChild? row27686Orientation.signs box27686_15_gram215_right 0 0 1 7 (-91084123580941) true = box27686_15_gram219_right := by decide +kernel

private def box27686_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram219_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731))).map Grid.toRows)
private def box27686_15_gram220_run0 : Option (Grid 12) := box27686_15_gram220_run0Rows.map Grid.ofRows
private theorem box27686_15_gram220_run0_eq : (box27686_15_gram219_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731)) = box27686_15_gram220_run0 := by decide +kernel

private theorem box27686_15_gram220_run : box27686_15_gram219_left.bind (run row27686Orientation.signs 6 0x714343717341439191749731) = box27686_15_gram220_run0 :=
  box27686_15_gram220_run0_eq

def box27686_15_gram220 : Tree 12 := .close 6 0x714343717341439191749731
private theorem box27686_15_gram220_checked : box27686_15_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram220_run (by decide +kernel)

private def box27686_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram219_right.bind (run row27686Orientation.signs 26 0x90749783703287a14091987197417341904132707094917497838173703287a143919871974132709174817387a1973187317031))).map Grid.toRows)
private def box27686_15_gram221_run0 : Option (Grid 12) := box27686_15_gram221_run0Rows.map Grid.ofRows
private theorem box27686_15_gram221_run0_eq : (box27686_15_gram219_right.bind (run row27686Orientation.signs 26 0x90749783703287a14091987197417341904132707094917497838173703287a143919871974132709174817387a1973187317031)) = box27686_15_gram221_run0 := by decide +kernel

private theorem box27686_15_gram221_run : box27686_15_gram219_right.bind (run row27686Orientation.signs 26 0x90749783703287a14091987197417341904132707094917497838173703287a143919871974132709174817387a1973187317031) = box27686_15_gram221_run0 :=
  box27686_15_gram221_run0_eq

def box27686_15_gram221 : Tree 12 := .close 26 0x90749783703287a14091987197417341904132707094917497838173703287a143919871974132709174817387a1973187317031
private theorem box27686_15_gram221_checked : box27686_15_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram221_run (by decide +kernel)

def box27686_15_gram219 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram220 box27686_15_gram221
private theorem box27686_15_gram219_checked : box27686_15_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram219_run box27686_15_gram219_left_eq box27686_15_gram219_right_eq box27686_15_gram220_checked box27686_15_gram221_checked

def box27686_15_gram215 : Tree 12 := .split 1 0xa471 3 7 (-56193265633395) box27686_15_gram216 box27686_15_gram219
private theorem box27686_15_gram215_checked : box27686_15_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram215_run box27686_15_gram215_left_eq box27686_15_gram215_right_eq box27686_15_gram216_checked box27686_15_gram219_checked

private def box27686_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram214_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_15_gram222_run0 : Option (Grid 12) := box27686_15_gram222_run0Rows.map Grid.ofRows
private theorem box27686_15_gram222_run0_eq : (box27686_15_gram214_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram222_run0 := by decide +kernel

private theorem box27686_15_gram222_run : box27686_15_gram214_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram222_run0 :=
  box27686_15_gram222_run0_eq

private def box27686_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_run0 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram222_left : Option (Grid 12) := box27686_15_gram222_leftRows.map Grid.ofRows
private theorem box27686_15_gram222_left_eq : splitChild? row27686Orientation.signs box27686_15_gram222_run0 0 0 3 7 (-56193265633395) false = box27686_15_gram222_left := by decide +kernel

private def box27686_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_run0 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram222_right : Option (Grid 12) := box27686_15_gram222_rightRows.map Grid.ofRows
private theorem box27686_15_gram222_right_eq : splitChild? row27686Orientation.signs box27686_15_gram222_run0 0 0 3 7 (-56193265633395) true = box27686_15_gram222_right := by decide +kernel

private theorem box27686_15_gram223_run : box27686_15_gram222_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram222_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram222_left

private def box27686_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram223_left : Option (Grid 12) := box27686_15_gram223_leftRows.map Grid.ofRows
private theorem box27686_15_gram223_left_eq : splitChild? row27686Orientation.signs box27686_15_gram222_left 0 0 1 7 (-91084123580941) false = box27686_15_gram223_left := by decide +kernel

private def box27686_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram223_right : Option (Grid 12) := box27686_15_gram223_rightRows.map Grid.ofRows
private theorem box27686_15_gram223_right_eq : splitChild? row27686Orientation.signs box27686_15_gram222_left 0 0 1 7 (-91084123580941) true = box27686_15_gram223_right := by decide +kernel

private def box27686_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram223_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371))).map Grid.toRows)
private def box27686_15_gram224_run0 : Option (Grid 12) := box27686_15_gram224_run0Rows.map Grid.ofRows
private theorem box27686_15_gram224_run0_eq : (box27686_15_gram223_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371)) = box27686_15_gram224_run0 := by decide +kernel

private theorem box27686_15_gram224_run : box27686_15_gram223_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371) = box27686_15_gram224_run0 :=
  box27686_15_gram224_run0_eq

def box27686_15_gram224 : Tree 12 := .close 5 0x754375a1547153714371
private theorem box27686_15_gram224_checked : box27686_15_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram223_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram224_run (by decide +kernel)

private def box27686_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram223_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram225_run0 : Option (Grid 12) := box27686_15_gram225_run0Rows.map Grid.ofRows
private theorem box27686_15_gram225_run0_eq : (box27686_15_gram223_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_15_gram225_run0 := by decide +kernel

private theorem box27686_15_gram225_run : box27686_15_gram223_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_15_gram225_run0 :=
  box27686_15_gram225_run0_eq

def box27686_15_gram225 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_15_gram225_checked : box27686_15_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram223_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram225_run (by decide +kernel)

def box27686_15_gram223 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram224 box27686_15_gram225
private theorem box27686_15_gram223_checked : box27686_15_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram222_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram223_run box27686_15_gram223_left_eq box27686_15_gram223_right_eq box27686_15_gram224_checked box27686_15_gram225_checked

private theorem box27686_15_gram226_run : box27686_15_gram222_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram222_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram222_right

private def box27686_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram226_left : Option (Grid 12) := box27686_15_gram226_leftRows.map Grid.ofRows
private theorem box27686_15_gram226_left_eq : splitChild? row27686Orientation.signs box27686_15_gram222_right 0 0 1 7 (-91084123580941) false = box27686_15_gram226_left := by decide +kernel

private def box27686_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram222_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram226_right : Option (Grid 12) := box27686_15_gram226_rightRows.map Grid.ofRows
private theorem box27686_15_gram226_right_eq : splitChild? row27686Orientation.signs box27686_15_gram222_right 0 0 1 7 (-91084123580941) true = box27686_15_gram226_right := by decide +kernel

private def box27686_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram226_left.bind (run row27686Orientation.signs 6 0x714343717341437575a35471))).map Grid.toRows)
private def box27686_15_gram227_run0 : Option (Grid 12) := box27686_15_gram227_run0Rows.map Grid.ofRows
private theorem box27686_15_gram227_run0_eq : (box27686_15_gram226_left.bind (run row27686Orientation.signs 6 0x714343717341437575a35471)) = box27686_15_gram227_run0 := by decide +kernel

private theorem box27686_15_gram227_run : box27686_15_gram226_left.bind (run row27686Orientation.signs 6 0x714343717341437575a35471) = box27686_15_gram227_run0 :=
  box27686_15_gram227_run0_eq

def box27686_15_gram227 : Tree 12 := .close 6 0x714343717341437575a35471
private theorem box27686_15_gram227_checked : box27686_15_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram226_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram227_run (by decide +kernel)

private def box27686_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram226_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371))).map Grid.toRows)
private def box27686_15_gram228_run0 : Option (Grid 12) := box27686_15_gram228_run0Rows.map Grid.ofRows
private theorem box27686_15_gram228_run0_eq : (box27686_15_gram226_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371)) = box27686_15_gram228_run0 := by decide +kernel

private theorem box27686_15_gram228_run : box27686_15_gram226_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371) = box27686_15_gram228_run0 :=
  box27686_15_gram228_run0_eq

def box27686_15_gram228 : Tree 12 := .close 5 0x3174437143a7a471a371
private theorem box27686_15_gram228_checked : box27686_15_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram226_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram228_run (by decide +kernel)

def box27686_15_gram226 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram227 box27686_15_gram228
private theorem box27686_15_gram226_checked : box27686_15_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram226_run box27686_15_gram226_left_eq box27686_15_gram226_right_eq box27686_15_gram227_checked box27686_15_gram228_checked

def box27686_15_gram222 : Tree 12 := .split 1 0x75a1 3 7 (-56193265633395) box27686_15_gram223 box27686_15_gram226
private theorem box27686_15_gram222_checked : box27686_15_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram222_run box27686_15_gram222_left_eq box27686_15_gram222_right_eq box27686_15_gram223_checked box27686_15_gram226_checked

def box27686_15_gram214 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram215 box27686_15_gram222
private theorem box27686_15_gram214_checked : box27686_15_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram214_run box27686_15_gram214_left_eq box27686_15_gram214_right_eq box27686_15_gram215_checked box27686_15_gram222_checked

private def box27686_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram213_right.bind (run row27686Orientation.signs 5 0x21307032327070327031))).map Grid.toRows)
private def box27686_15_gram229_run0 : Option (Grid 12) := box27686_15_gram229_run0Rows.map Grid.ofRows
private theorem box27686_15_gram229_run0_eq : (box27686_15_gram213_right.bind (run row27686Orientation.signs 5 0x21307032327070327031)) = box27686_15_gram229_run0 := by decide +kernel

private theorem box27686_15_gram229_run : box27686_15_gram213_right.bind (run row27686Orientation.signs 5 0x21307032327070327031) = box27686_15_gram229_run0 :=
  box27686_15_gram229_run0_eq

private def box27686_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_run0 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram229_left : Option (Grid 12) := box27686_15_gram229_leftRows.map Grid.ofRows
private theorem box27686_15_gram229_left_eq : splitChild? row27686Orientation.signs box27686_15_gram229_run0 0 0 1 10 (67952274218334) false = box27686_15_gram229_left := by decide +kernel

private def box27686_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_run0 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram229_right : Option (Grid 12) := box27686_15_gram229_rightRows.map Grid.ofRows
private theorem box27686_15_gram229_right_eq : splitChild? row27686Orientation.signs box27686_15_gram229_run0 0 0 1 10 (67952274218334) true = box27686_15_gram229_right := by decide +kernel

private theorem box27686_15_gram230_run : box27686_15_gram229_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram229_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram229_left

private def box27686_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_left 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram230_left : Option (Grid 12) := box27686_15_gram230_leftRows.map Grid.ofRows
private theorem box27686_15_gram230_left_eq : splitChild? row27686Orientation.signs box27686_15_gram229_left 0 0 3 7 (-56193265633395) false = box27686_15_gram230_left := by decide +kernel

private def box27686_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_left 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram230_right : Option (Grid 12) := box27686_15_gram230_rightRows.map Grid.ofRows
private theorem box27686_15_gram230_right_eq : splitChild? row27686Orientation.signs box27686_15_gram229_left 0 0 3 7 (-56193265633395) true = box27686_15_gram230_right := by decide +kernel

private def box27686_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram230_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270))).map Grid.toRows)
private def box27686_15_gram231_run0 : Option (Grid 12) := box27686_15_gram231_run0Rows.map Grid.ofRows
private theorem box27686_15_gram231_run0_eq : (box27686_15_gram230_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270)) = box27686_15_gram231_run0 := by decide +kernel

private theorem box27686_15_gram231_run : box27686_15_gram230_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270) = box27686_15_gram231_run0 :=
  box27686_15_gram231_run0_eq

def box27686_15_gram231 : Tree 12 := .close 10 0x7321213071203210217370323270213070323270
private theorem box27686_15_gram231_checked : box27686_15_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram231_run (by decide +kernel)

private def box27686_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram230_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270))).map Grid.toRows)
private def box27686_15_gram232_run0 : Option (Grid 12) := box27686_15_gram232_run0Rows.map Grid.ofRows
private theorem box27686_15_gram232_run0_eq : (box27686_15_gram230_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270)) = box27686_15_gram232_run0 := by decide +kernel

private theorem box27686_15_gram232_run : box27686_15_gram230_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270) = box27686_15_gram232_run0 :=
  box27686_15_gram232_run0_eq

def box27686_15_gram232 : Tree 12 := .close 8 0x31202173327173212130321021733270
private theorem box27686_15_gram232_checked : box27686_15_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram232_run (by decide +kernel)

def box27686_15_gram230 : Tree 12 := .split 0 0x0 3 7 (-56193265633395) box27686_15_gram231 box27686_15_gram232
private theorem box27686_15_gram230_checked : box27686_15_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram230_run box27686_15_gram230_left_eq box27686_15_gram230_right_eq box27686_15_gram231_checked box27686_15_gram232_checked

private theorem box27686_15_gram233_run : box27686_15_gram229_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram229_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram229_right

private def box27686_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_right 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram233_left : Option (Grid 12) := box27686_15_gram233_leftRows.map Grid.ofRows
private theorem box27686_15_gram233_left_eq : splitChild? row27686Orientation.signs box27686_15_gram229_right 0 0 3 7 (-56193265633395) false = box27686_15_gram233_left := by decide +kernel

private def box27686_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram229_right 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram233_right : Option (Grid 12) := box27686_15_gram233_rightRows.map Grid.ofRows
private theorem box27686_15_gram233_right_eq : splitChild? row27686Orientation.signs box27686_15_gram229_right 0 0 3 7 (-56193265633395) true = box27686_15_gram233_right := by decide +kernel

private def box27686_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram233_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270))).map Grid.toRows)
private def box27686_15_gram234_run0 : Option (Grid 12) := box27686_15_gram234_run0Rows.map Grid.ofRows
private theorem box27686_15_gram234_run0_eq : (box27686_15_gram233_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270)) = box27686_15_gram234_run0 := by decide +kernel

private theorem box27686_15_gram234_run : box27686_15_gram233_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370323270213070323270) = box27686_15_gram234_run0 :=
  box27686_15_gram234_run0_eq

def box27686_15_gram234 : Tree 12 := .close 10 0x7321213071203210217370323270213070323270
private theorem box27686_15_gram234_checked : box27686_15_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram234_run (by decide +kernel)

private def box27686_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram233_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270))).map Grid.toRows)
private def box27686_15_gram235_run0 : Option (Grid 12) := box27686_15_gram235_run0Rows.map Grid.ofRows
private theorem box27686_15_gram235_run0_eq : (box27686_15_gram233_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270)) = box27686_15_gram235_run0 := by decide +kernel

private theorem box27686_15_gram235_run : box27686_15_gram233_right.bind (run row27686Orientation.signs 8 0x31202173327173212130321021733270) = box27686_15_gram235_run0 :=
  box27686_15_gram235_run0_eq

def box27686_15_gram235 : Tree 12 := .close 8 0x31202173327173212130321021733270
private theorem box27686_15_gram235_checked : box27686_15_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram235_run (by decide +kernel)

def box27686_15_gram233 : Tree 12 := .split 0 0x0 3 7 (-56193265633395) box27686_15_gram234 box27686_15_gram235
private theorem box27686_15_gram233_checked : box27686_15_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram233_run box27686_15_gram233_left_eq box27686_15_gram233_right_eq box27686_15_gram234_checked box27686_15_gram235_checked

def box27686_15_gram229 : Tree 12 := .split 5 0x21307032327070327031 1 10 (67952274218334) box27686_15_gram230 box27686_15_gram233
private theorem box27686_15_gram229_checked : box27686_15_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram229_run box27686_15_gram229_left_eq box27686_15_gram229_right_eq box27686_15_gram230_checked box27686_15_gram233_checked

def box27686_15_gram213 : Tree 12 := .split 0 0x0 1 7 (-67952274218334) box27686_15_gram214 box27686_15_gram229
theorem box27686_15_gram213_checked : box27686_15_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram213_run box27686_15_gram213_left_eq box27686_15_gram213_right_eq box27686_15_gram214_checked box27686_15_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
