module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram213_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram214_run0 : Option (Grid 12) := box27031_8_gram214_run0Rows.map Grid.ofRows
private theorem box27031_8_gram214_run0_eq : (box27031_8_gram213_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram214_run0 := by decide +kernel

private theorem box27031_8_gram214_run : box27031_8_gram213_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram214_run0 :=
  box27031_8_gram214_run0_eq

private def box27031_8_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram214_run0 0 0 0 10 (-65818790487640) false).map Grid.toRows)
private def box27031_8_gram214_left : Option (Grid 12) := box27031_8_gram214_leftRows.map Grid.ofRows
private theorem box27031_8_gram214_left_eq : splitChild? row27031Orientation.signs box27031_8_gram214_run0 0 0 0 10 (-65818790487640) false = box27031_8_gram214_left := by decide +kernel

private def box27031_8_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram214_run0 0 0 0 10 (-65818790487640) true).map Grid.toRows)
private def box27031_8_gram214_right : Option (Grid 12) := box27031_8_gram214_rightRows.map Grid.ofRows
private theorem box27031_8_gram214_right_eq : splitChild? row27031Orientation.signs box27031_8_gram214_run0 0 0 0 10 (-65818790487640) true = box27031_8_gram214_right := by decide +kernel

private def box27031_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram214_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_8_gram215_run0 : Option (Grid 12) := box27031_8_gram215_run0Rows.map Grid.ofRows
private theorem box27031_8_gram215_run0_eq : (box27031_8_gram214_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_8_gram215_run0 := by decide +kernel

private theorem box27031_8_gram215_run : box27031_8_gram214_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_8_gram215_run0 :=
  box27031_8_gram215_run0_eq

private def box27031_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram215_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram215_left : Option (Grid 12) := box27031_8_gram215_leftRows.map Grid.ofRows
private theorem box27031_8_gram215_left_eq : splitChild? row27031Orientation.signs box27031_8_gram215_run0 0 0 0 7 (160892363325204) false = box27031_8_gram215_left := by decide +kernel

private def box27031_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram215_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram215_right : Option (Grid 12) := box27031_8_gram215_rightRows.map Grid.ofRows
private theorem box27031_8_gram215_right_eq : splitChild? row27031Orientation.signs box27031_8_gram215_run0 0 0 0 7 (160892363325204) true = box27031_8_gram215_right := by decide +kernel

private theorem box27031_8_gram216_run : box27031_8_gram215_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram215_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram215_left

private def box27031_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram215_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram216_left : Option (Grid 12) := box27031_8_gram216_leftRows.map Grid.ofRows
private theorem box27031_8_gram216_left_eq : splitChild? row27031Orientation.signs box27031_8_gram215_left 0 0 4 7 (-160892363325204) false = box27031_8_gram216_left := by decide +kernel

private def box27031_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram215_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram216_right : Option (Grid 12) := box27031_8_gram216_rightRows.map Grid.ofRows
private theorem box27031_8_gram216_right_eq : splitChild? row27031Orientation.signs box27031_8_gram215_left 0 0 4 7 (-160892363325204) true = box27031_8_gram216_right := by decide +kernel

private def box27031_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram216_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram217_run0 : Option (Grid 12) := box27031_8_gram217_run0Rows.map Grid.ofRows
private theorem box27031_8_gram217_run0_eq : (box27031_8_gram216_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram217_run0 := by decide +kernel

private theorem box27031_8_gram217_run : box27031_8_gram216_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram217_run0 :=
  box27031_8_gram217_run0_eq

private def box27031_8_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram217_run0 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram217_left : Option (Grid 12) := box27031_8_gram217_leftRows.map Grid.ofRows
private theorem box27031_8_gram217_left_eq : splitChild? row27031Orientation.signs box27031_8_gram217_run0 0 0 0 10 (-89367793123185) false = box27031_8_gram217_left := by decide +kernel

private def box27031_8_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram217_run0 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram217_right : Option (Grid 12) := box27031_8_gram217_rightRows.map Grid.ofRows
private theorem box27031_8_gram217_right_eq : splitChild? row27031Orientation.signs box27031_8_gram217_run0 0 0 0 10 (-89367793123185) true = box27031_8_gram217_right := by decide +kernel

private def box27031_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram217_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_8_gram218_run0 : Option (Grid 12) := box27031_8_gram218_run0Rows.map Grid.ofRows
private theorem box27031_8_gram218_run0_eq : (box27031_8_gram217_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_8_gram218_run0 := by decide +kernel

private theorem box27031_8_gram218_run : box27031_8_gram217_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_8_gram218_run0 :=
  box27031_8_gram218_run0_eq

private def box27031_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram218_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram218_left : Option (Grid 12) := box27031_8_gram218_leftRows.map Grid.ofRows
private theorem box27031_8_gram218_left_eq : splitChild? row27031Orientation.signs box27031_8_gram218_run0 0 0 0 7 (137782141837352) false = box27031_8_gram218_left := by decide +kernel

private def box27031_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram218_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram218_right : Option (Grid 12) := box27031_8_gram218_rightRows.map Grid.ofRows
private theorem box27031_8_gram218_right_eq : splitChild? row27031Orientation.signs box27031_8_gram218_run0 0 0 0 7 (137782141837352) true = box27031_8_gram218_right := by decide +kernel

private def box27031_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram218_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_8_gram219_run0 : Option (Grid 12) := box27031_8_gram219_run0Rows.map Grid.ofRows
private theorem box27031_8_gram219_run0_eq : (box27031_8_gram218_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140)) = box27031_8_gram219_run0 := by decide +kernel

private theorem box27031_8_gram219_run : box27031_8_gram218_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140) = box27031_8_gram219_run0 :=
  box27031_8_gram219_run0_eq

private def box27031_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram219_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram219_left : Option (Grid 12) := box27031_8_gram219_leftRows.map Grid.ofRows
private theorem box27031_8_gram219_left_eq : splitChild? row27031Orientation.signs box27031_8_gram219_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram219_left := by decide +kernel

private def box27031_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram219_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram219_right : Option (Grid 12) := box27031_8_gram219_rightRows.map Grid.ofRows
private theorem box27031_8_gram219_right_eq : splitChild? row27031Orientation.signs box27031_8_gram219_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram219_right := by decide +kernel

private def box27031_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram219_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340))).map Grid.toRows)
private def box27031_8_gram220_run0 : Option (Grid 12) := box27031_8_gram220_run0Rows.map Grid.ofRows
private theorem box27031_8_gram220_run0_eq : (box27031_8_gram219_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340)) = box27031_8_gram220_run0 := by decide +kernel

private theorem box27031_8_gram220_run : box27031_8_gram219_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340) = box27031_8_gram220_run0 :=
  box27031_8_gram220_run0_eq

def box27031_8_gram220 : Tree 12 := .close 10 0x90439372907292a1a97190719341917471947340
private theorem box27031_8_gram220_checked : box27031_8_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram219_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram220_run (by decide +kernel)

private def box27031_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram219_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_8_gram221_run0 : Option (Grid 12) := box27031_8_gram221_run0Rows.map Grid.ofRows
private theorem box27031_8_gram221_run0_eq : (box27031_8_gram219_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_8_gram221_run0 := by decide +kernel

private theorem box27031_8_gram221_run : box27031_8_gram219_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_8_gram221_run0 :=
  box27031_8_gram221_run0_eq

def box27031_8_gram221 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_8_gram221_checked : box27031_8_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram219_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram221_run (by decide +kernel)

def box27031_8_gram219 : Tree 12 := .split 9 0x42312130429732a0a130a3209174a2707140 4 7 (-184002584813056) box27031_8_gram220 box27031_8_gram221
private theorem box27031_8_gram219_checked : box27031_8_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram218_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram219_run box27031_8_gram219_left_eq box27031_8_gram219_right_eq box27031_8_gram220_checked box27031_8_gram221_checked

private def box27031_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram218_right.bind (run row27031Orientation.signs 22 0x21404210429792a421434231a49021304297907292a1a971907132a0a430a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_8_gram222_run0 : Option (Grid 12) := box27031_8_gram222_run0Rows.map Grid.ofRows
private theorem box27031_8_gram222_run0_eq : (box27031_8_gram218_right.bind (run row27031Orientation.signs 22 0x21404210429792a421434231a49021304297907292a1a971907132a0a430a1302130a320917432a0a2707140)) = box27031_8_gram222_run0 := by decide +kernel

private theorem box27031_8_gram222_run : box27031_8_gram218_right.bind (run row27031Orientation.signs 22 0x21404210429792a421434231a49021304297907292a1a971907132a0a430a1302130a320917432a0a2707140) = box27031_8_gram222_run0 :=
  box27031_8_gram222_run0_eq

def box27031_8_gram222 : Tree 12 := .close 22 0x21404210429792a421434231a49021304297907292a1a971907132a0a430a1302130a320917432a0a2707140
private theorem box27031_8_gram222_checked : box27031_8_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram218_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram222_run (by decide +kernel)

def box27031_8_gram218 : Tree 12 := .split 1 0xa340 0 7 (137782141837352) box27031_8_gram219 box27031_8_gram222
private theorem box27031_8_gram218_checked : box27031_8_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram217_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram218_run box27031_8_gram218_left_eq box27031_8_gram218_right_eq box27031_8_gram219_checked box27031_8_gram222_checked

private def box27031_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram217_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_8_gram223_run0 : Option (Grid 12) := box27031_8_gram223_run0Rows.map Grid.ofRows
private theorem box27031_8_gram223_run0_eq : (box27031_8_gram217_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_8_gram223_run0 := by decide +kernel

private theorem box27031_8_gram223_run : box27031_8_gram217_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_8_gram223_run0 :=
  box27031_8_gram223_run0_eq

private def box27031_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram223_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram223_left : Option (Grid 12) := box27031_8_gram223_leftRows.map Grid.ofRows
private theorem box27031_8_gram223_left_eq : splitChild? row27031Orientation.signs box27031_8_gram223_run0 0 0 0 7 (137782141837352) false = box27031_8_gram223_left := by decide +kernel

private def box27031_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram223_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram223_right : Option (Grid 12) := box27031_8_gram223_rightRows.map Grid.ofRows
private theorem box27031_8_gram223_right_eq : splitChild? row27031Orientation.signs box27031_8_gram223_run0 0 0 0 7 (137782141837352) true = box27031_8_gram223_right := by decide +kernel

private def box27031_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram223_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_8_gram224_run0 : Option (Grid 12) := box27031_8_gram224_run0Rows.map Grid.ofRows
private theorem box27031_8_gram224_run0_eq : (box27031_8_gram223_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_8_gram224_run0 := by decide +kernel

private theorem box27031_8_gram224_run : box27031_8_gram223_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_8_gram224_run0 :=
  box27031_8_gram224_run0_eq

private def box27031_8_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram224_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram224_left : Option (Grid 12) := box27031_8_gram224_leftRows.map Grid.ofRows
private theorem box27031_8_gram224_left_eq : splitChild? row27031Orientation.signs box27031_8_gram224_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram224_left := by decide +kernel

private def box27031_8_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram224_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram224_right : Option (Grid 12) := box27031_8_gram224_rightRows.map Grid.ofRows
private theorem box27031_8_gram224_right_eq : splitChild? row27031Orientation.signs box27031_8_gram224_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram224_right := by decide +kernel

private def box27031_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram224_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140))).map Grid.toRows)
private def box27031_8_gram225_run0 : Option (Grid 12) := box27031_8_gram225_run0Rows.map Grid.ofRows
private theorem box27031_8_gram225_run0_eq : (box27031_8_gram224_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140)) = box27031_8_gram225_run0 := by decide +kernel

private theorem box27031_8_gram225_run : box27031_8_gram224_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140) = box27031_8_gram225_run0 :=
  box27031_8_gram225_run0_eq

def box27031_8_gram225 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174719473407140
private theorem box27031_8_gram225_checked : box27031_8_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram224_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram225_run (by decide +kernel)

private def box27031_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram224_right.bind (run row27031Orientation.signs 12 0x109390439372907292a1a9719341a1309174a37073407140))).map Grid.toRows)
private def box27031_8_gram226_run0 : Option (Grid 12) := box27031_8_gram226_run0Rows.map Grid.ofRows
private theorem box27031_8_gram226_run0_eq : (box27031_8_gram224_right.bind (run row27031Orientation.signs 12 0x109390439372907292a1a9719341a1309174a37073407140)) = box27031_8_gram226_run0 := by decide +kernel

private theorem box27031_8_gram226_run : box27031_8_gram224_right.bind (run row27031Orientation.signs 12 0x109390439372907292a1a9719341a1309174a37073407140) = box27031_8_gram226_run0 :=
  box27031_8_gram226_run0_eq

def box27031_8_gram226 : Tree 12 := .close 12 0x109390439372907292a1a9719341a1309174a37073407140
private theorem box27031_8_gram226_checked : box27031_8_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram224_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram226_run (by decide +kernel)

def box27031_8_gram224 : Tree 12 := .split 3 0x213032a0a270 4 7 (-184002584813056) box27031_8_gram225 box27031_8_gram226
private theorem box27031_8_gram224_checked : box27031_8_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram223_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram224_run box27031_8_gram224_left_eq box27031_8_gram224_right_eq box27031_8_gram225_checked box27031_8_gram226_checked

private def box27031_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram223_right.bind (run row27031Orientation.signs 10 0x92a7a971a1302130917432a0a270734071407320))).map Grid.toRows)
private def box27031_8_gram227_run0 : Option (Grid 12) := box27031_8_gram227_run0Rows.map Grid.ofRows
private theorem box27031_8_gram227_run0_eq : (box27031_8_gram223_right.bind (run row27031Orientation.signs 10 0x92a7a971a1302130917432a0a270734071407320)) = box27031_8_gram227_run0 := by decide +kernel

private theorem box27031_8_gram227_run : box27031_8_gram223_right.bind (run row27031Orientation.signs 10 0x92a7a971a1302130917432a0a270734071407320) = box27031_8_gram227_run0 :=
  box27031_8_gram227_run0_eq

private def box27031_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram227_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram227_left : Option (Grid 12) := box27031_8_gram227_leftRows.map Grid.ofRows
private theorem box27031_8_gram227_left_eq : splitChild? row27031Orientation.signs box27031_8_gram227_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram227_left := by decide +kernel

private def box27031_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram227_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram227_right : Option (Grid 12) := box27031_8_gram227_rightRows.map Grid.ofRows
private theorem box27031_8_gram227_right_eq : splitChild? row27031Orientation.signs box27031_8_gram227_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram227_right := by decide +kernel

private def box27031_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram227_left.bind (run row27031Orientation.signs 17 0x90439372907290719341734192319170217071949374917421739072703273407140))).map Grid.toRows)
private def box27031_8_gram228_run0 : Option (Grid 12) := box27031_8_gram228_run0Rows.map Grid.ofRows
private theorem box27031_8_gram228_run0_eq : (box27031_8_gram227_left.bind (run row27031Orientation.signs 17 0x90439372907290719341734192319170217071949374917421739072703273407140)) = box27031_8_gram228_run0 := by decide +kernel

private theorem box27031_8_gram228_run : box27031_8_gram227_left.bind (run row27031Orientation.signs 17 0x90439372907290719341734192319170217071949374917421739072703273407140) = box27031_8_gram228_run0 :=
  box27031_8_gram228_run0_eq

def box27031_8_gram228 : Tree 12 := .close 17 0x90439372907290719341734192319170217071949374917421739072703273407140
private theorem box27031_8_gram228_checked : box27031_8_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram227_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram228_run (by decide +kernel)

private def box27031_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram227_right.bind (run row27031Orientation.signs 15 0x2097709490439372907292a1a9719071934132a0a340a420429791747140))).map Grid.toRows)
private def box27031_8_gram229_run0 : Option (Grid 12) := box27031_8_gram229_run0Rows.map Grid.ofRows
private theorem box27031_8_gram229_run0_eq : (box27031_8_gram227_right.bind (run row27031Orientation.signs 15 0x2097709490439372907292a1a9719071934132a0a340a420429791747140)) = box27031_8_gram229_run0 := by decide +kernel

private theorem box27031_8_gram229_run : box27031_8_gram227_right.bind (run row27031Orientation.signs 15 0x2097709490439372907292a1a9719071934132a0a340a420429791747140) = box27031_8_gram229_run0 :=
  box27031_8_gram229_run0_eq

def box27031_8_gram229 : Tree 12 := .close 15 0x2097709490439372907292a1a9719071934132a0a340a420429791747140
private theorem box27031_8_gram229_checked : box27031_8_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram227_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram229_run (by decide +kernel)

def box27031_8_gram227 : Tree 12 := .split 10 0x92a7a971a1302130917432a0a270734071407320 4 7 (-184002584813056) box27031_8_gram228 box27031_8_gram229
private theorem box27031_8_gram227_checked : box27031_8_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram223_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram227_run box27031_8_gram227_left_eq box27031_8_gram227_right_eq box27031_8_gram228_checked box27031_8_gram229_checked

def box27031_8_gram223 : Tree 12 := .split 1 0xa340 0 7 (137782141837352) box27031_8_gram224 box27031_8_gram227
private theorem box27031_8_gram223_checked : box27031_8_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram217_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram223_run box27031_8_gram223_left_eq box27031_8_gram223_right_eq box27031_8_gram224_checked box27031_8_gram227_checked

def box27031_8_gram217 : Tree 12 := .split 2 0xa4977194 0 10 (-89367793123185) box27031_8_gram218 box27031_8_gram223
private theorem box27031_8_gram217_checked : box27031_8_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram216_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram217_run box27031_8_gram217_left_eq box27031_8_gram217_right_eq box27031_8_gram218_checked box27031_8_gram223_checked

private theorem box27031_8_gram230_run : box27031_8_gram216_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram216_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram216_right

private def box27031_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram216_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram230_left : Option (Grid 12) := box27031_8_gram230_leftRows.map Grid.ofRows
private theorem box27031_8_gram230_left_eq : splitChild? row27031Orientation.signs box27031_8_gram216_right 0 0 0 10 (-89367793123185) false = box27031_8_gram230_left := by decide +kernel

private def box27031_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram216_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram230_right : Option (Grid 12) := box27031_8_gram230_rightRows.map Grid.ofRows
private theorem box27031_8_gram230_right_eq : splitChild? row27031Orientation.signs box27031_8_gram216_right 0 0 0 10 (-89367793123185) true = box27031_8_gram230_right := by decide +kernel

private theorem box27031_8_gram231_run : box27031_8_gram230_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram230_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram230_left

private def box27031_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram230_left 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram231_left : Option (Grid 12) := box27031_8_gram231_leftRows.map Grid.ofRows
private theorem box27031_8_gram231_left_eq : splitChild? row27031Orientation.signs box27031_8_gram230_left 0 0 0 7 (137782141837352) false = box27031_8_gram231_left := by decide +kernel

private def box27031_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram230_left 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram231_right : Option (Grid 12) := box27031_8_gram231_rightRows.map Grid.ofRows
private theorem box27031_8_gram231_right_eq : splitChild? row27031Orientation.signs box27031_8_gram230_left 0 0 0 7 (137782141837352) true = box27031_8_gram231_right := by decide +kernel

private def box27031_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram231_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270))).map Grid.toRows)
private def box27031_8_gram232_run0 : Option (Grid 12) := box27031_8_gram232_run0Rows.map Grid.ofRows
private theorem box27031_8_gram232_run0_eq : (box27031_8_gram231_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270)) = box27031_8_gram232_run0 := by decide +kernel

private theorem box27031_8_gram232_run : box27031_8_gram231_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270) = box27031_8_gram232_run0 :=
  box27031_8_gram232_run0_eq

private def box27031_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram232_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram232_left : Option (Grid 12) := box27031_8_gram232_leftRows.map Grid.ofRows
private theorem box27031_8_gram232_left_eq : splitChild? row27031Orientation.signs box27031_8_gram232_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram232_left := by decide +kernel

private def box27031_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram232_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram232_right : Option (Grid 12) := box27031_8_gram232_rightRows.map Grid.ofRows
private theorem box27031_8_gram232_right_eq : splitChild? row27031Orientation.signs box27031_8_gram232_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram232_right := by decide +kernel

private def box27031_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram232_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a971a470a430a13071302130a4979174a370327073407140))).map Grid.toRows)
private def box27031_8_gram233_run0 : Option (Grid 12) := box27031_8_gram233_run0Rows.map Grid.ofRows
private theorem box27031_8_gram233_run0_eq : (box27031_8_gram232_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a971a470a430a13071302130a4979174a370327073407140)) = box27031_8_gram233_run0 := by decide +kernel

private theorem box27031_8_gram233_run : box27031_8_gram232_left.bind (run row27031Orientation.signs 16 0xa094a974907292a1a971a470a430a13071302130a4979174a370327073407140) = box27031_8_gram233_run0 :=
  box27031_8_gram233_run0_eq

def box27031_8_gram233 : Tree 12 := .close 16 0xa094a974907292a1a971a470a430a13071302130a4979174a370327073407140
private theorem box27031_8_gram233_checked : box27031_8_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram232_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram233_run (by decide +kernel)

private def box27031_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram232_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_8_gram234_run0 : Option (Grid 12) := box27031_8_gram234_run0Rows.map Grid.ofRows
private theorem box27031_8_gram234_run0_eq : (box27031_8_gram232_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_8_gram234_run0 := by decide +kernel

private theorem box27031_8_gram234_run : box27031_8_gram232_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_8_gram234_run0 :=
  box27031_8_gram234_run0_eq

def box27031_8_gram234 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_8_gram234_checked : box27031_8_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram232_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram234_run (by decide +kernel)

def box27031_8_gram232 : Tree 12 := .split 5 0x9174a4307130a320a270 4 7 (-137782141837352) box27031_8_gram233 box27031_8_gram234
private theorem box27031_8_gram232_checked : box27031_8_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram231_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram232_run box27031_8_gram232_left_eq box27031_8_gram232_right_eq box27031_8_gram233_checked box27031_8_gram234_checked

private def box27031_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram231_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320))).map Grid.toRows)
private def box27031_8_gram235_run0 : Option (Grid 12) := box27031_8_gram235_run0Rows.map Grid.ofRows
private theorem box27031_8_gram235_run0_eq : (box27031_8_gram231_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320)) = box27031_8_gram235_run0 := by decide +kernel

private theorem box27031_8_gram235_run : box27031_8_gram231_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320) = box27031_8_gram235_run0 :=
  box27031_8_gram235_run0_eq

private def box27031_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram235_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram235_left : Option (Grid 12) := box27031_8_gram235_leftRows.map Grid.ofRows
private theorem box27031_8_gram235_left_eq : splitChild? row27031Orientation.signs box27031_8_gram235_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram235_left := by decide +kernel

private def box27031_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram235_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram235_right : Option (Grid 12) := box27031_8_gram235_rightRows.map Grid.ofRows
private theorem box27031_8_gram235_right_eq : splitChild? row27031Orientation.signs box27031_8_gram235_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram235_right := by decide +kernel

private def box27031_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram235_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a9719071a4707140a430a13071309174a37073407140))).map Grid.toRows)
private def box27031_8_gram236_run0 : Option (Grid 12) := box27031_8_gram236_run0Rows.map Grid.ofRows
private theorem box27031_8_gram236_run0_eq : (box27031_8_gram235_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a9719071a4707140a430a13071309174a37073407140)) = box27031_8_gram236_run0 := by decide +kernel

private theorem box27031_8_gram236_run : box27031_8_gram235_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a9719071a4707140a430a13071309174a37073407140) = box27031_8_gram236_run0 :=
  box27031_8_gram236_run0_eq

def box27031_8_gram236 : Tree 12 := .close 15 0xa0949074907292a1a9719071a4707140a430a13071309174a37073407140
private theorem box27031_8_gram236_checked : box27031_8_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram235_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram236_run (by decide +kernel)

private def box27031_8_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram235_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140))).map Grid.toRows)
private def box27031_8_gram237_run0 : Option (Grid 12) := box27031_8_gram237_run0Rows.map Grid.ofRows
private theorem box27031_8_gram237_run0_eq : (box27031_8_gram235_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140)) = box27031_8_gram237_run0 := by decide +kernel

private theorem box27031_8_gram237_run : box27031_8_gram235_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a0a4707140) = box27031_8_gram237_run0 :=
  box27031_8_gram237_run0_eq

def box27031_8_gram237 : Tree 12 := .close 6 0x429792a1a97142a0a4707140
private theorem box27031_8_gram237_checked : box27031_8_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram235_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram237_run (by decide +kernel)

def box27031_8_gram235 : Tree 12 := .split 11 0x2130917432a0a430a1307130a320a270734071407320 4 7 (-137782141837352) box27031_8_gram236 box27031_8_gram237
private theorem box27031_8_gram235_checked : box27031_8_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram231_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram235_run box27031_8_gram235_left_eq box27031_8_gram235_right_eq box27031_8_gram236_checked box27031_8_gram237_checked

def box27031_8_gram231 : Tree 12 := .split 0 0x0 0 7 (137782141837352) box27031_8_gram232 box27031_8_gram235
private theorem box27031_8_gram231_checked : box27031_8_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram230_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram231_run box27031_8_gram231_left_eq box27031_8_gram231_right_eq box27031_8_gram232_checked box27031_8_gram235_checked

private def box27031_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram230_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram238_run0 : Option (Grid 12) := box27031_8_gram238_run0Rows.map Grid.ofRows
private theorem box27031_8_gram238_run0_eq : (box27031_8_gram230_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram238_run0 := by decide +kernel

private theorem box27031_8_gram238_run : box27031_8_gram230_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram238_run0 :=
  box27031_8_gram238_run0_eq

private def box27031_8_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram238_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram238_left : Option (Grid 12) := box27031_8_gram238_leftRows.map Grid.ofRows
private theorem box27031_8_gram238_left_eq : splitChild? row27031Orientation.signs box27031_8_gram238_run0 0 0 0 7 (137782141837352) false = box27031_8_gram238_left := by decide +kernel

private def box27031_8_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram238_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram238_right : Option (Grid 12) := box27031_8_gram238_rightRows.map Grid.ofRows
private theorem box27031_8_gram238_right_eq : splitChild? row27031Orientation.signs box27031_8_gram238_run0 0 0 0 7 (137782141837352) true = box27031_8_gram238_right := by decide +kernel

private def box27031_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram238_left.bind (run row27031Orientation.signs 4 0x91747130a2707340))).map Grid.toRows)
private def box27031_8_gram239_run0 : Option (Grid 12) := box27031_8_gram239_run0Rows.map Grid.ofRows
private theorem box27031_8_gram239_run0_eq : (box27031_8_gram238_left.bind (run row27031Orientation.signs 4 0x91747130a2707340)) = box27031_8_gram239_run0 := by decide +kernel

private theorem box27031_8_gram239_run : box27031_8_gram238_left.bind (run row27031Orientation.signs 4 0x91747130a2707340) = box27031_8_gram239_run0 :=
  box27031_8_gram239_run0_eq

private def box27031_8_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram239_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram239_left : Option (Grid 12) := box27031_8_gram239_leftRows.map Grid.ofRows
private theorem box27031_8_gram239_left_eq : splitChild? row27031Orientation.signs box27031_8_gram239_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram239_left := by decide +kernel

private def box27031_8_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram239_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram239_right : Option (Grid 12) := box27031_8_gram239_rightRows.map Grid.ofRows
private theorem box27031_8_gram239_right_eq : splitChild? row27031Orientation.signs box27031_8_gram239_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram239_right := by decide +kernel

private def box27031_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram239_left.bind (run row27031Orientation.signs 14 0x209492749074907292a1a971a140714021407194917442a0a4707140))).map Grid.toRows)
private def box27031_8_gram240_run0 : Option (Grid 12) := box27031_8_gram240_run0Rows.map Grid.ofRows
private theorem box27031_8_gram240_run0_eq : (box27031_8_gram239_left.bind (run row27031Orientation.signs 14 0x209492749074907292a1a971a140714021407194917442a0a4707140)) = box27031_8_gram240_run0 := by decide +kernel

private theorem box27031_8_gram240_run : box27031_8_gram239_left.bind (run row27031Orientation.signs 14 0x209492749074907292a1a971a140714021407194917442a0a4707140) = box27031_8_gram240_run0 :=
  box27031_8_gram240_run0_eq

def box27031_8_gram240 : Tree 12 := .close 14 0x209492749074907292a1a971a140714021407194917442a0a4707140
private theorem box27031_8_gram240_checked : box27031_8_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram240_run (by decide +kernel)

private def box27031_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram239_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_8_gram241_run0 : Option (Grid 12) := box27031_8_gram241_run0Rows.map Grid.ofRows
private theorem box27031_8_gram241_run0_eq : (box27031_8_gram239_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_8_gram241_run0 := by decide +kernel

private theorem box27031_8_gram241_run : box27031_8_gram239_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_8_gram241_run0 :=
  box27031_8_gram241_run0_eq

def box27031_8_gram241 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_8_gram241_checked : box27031_8_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram239_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram241_run (by decide +kernel)

def box27031_8_gram239 : Tree 12 := .split 4 0x91747130a2707340 4 7 (-137782141837352) box27031_8_gram240 box27031_8_gram241
private theorem box27031_8_gram239_checked : box27031_8_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram238_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram239_run box27031_8_gram239_left_eq box27031_8_gram239_right_eq box27031_8_gram240_checked box27031_8_gram241_checked

private def box27031_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram238_right.bind (run row27031Orientation.signs 4 0x7130a27073407320))).map Grid.toRows)
private def box27031_8_gram242_run0 : Option (Grid 12) := box27031_8_gram242_run0Rows.map Grid.ofRows
private theorem box27031_8_gram242_run0_eq : (box27031_8_gram238_right.bind (run row27031Orientation.signs 4 0x7130a27073407320)) = box27031_8_gram242_run0 := by decide +kernel

private theorem box27031_8_gram242_run : box27031_8_gram238_right.bind (run row27031Orientation.signs 4 0x7130a27073407320) = box27031_8_gram242_run0 :=
  box27031_8_gram242_run0_eq

private def box27031_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram242_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram242_left : Option (Grid 12) := box27031_8_gram242_leftRows.map Grid.ofRows
private theorem box27031_8_gram242_left_eq : splitChild? row27031Orientation.signs box27031_8_gram242_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram242_left := by decide +kernel

private def box27031_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram242_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram242_right : Option (Grid 12) := box27031_8_gram242_rightRows.map Grid.ofRows
private theorem box27031_8_gram242_right_eq : splitChild? row27031Orientation.signs box27031_8_gram242_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram242_right := by decide +kernel

private def box27031_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram242_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97142a0a470a430a130713021309174a370327073407140))).map Grid.toRows)
private def box27031_8_gram243_run0 : Option (Grid 12) := box27031_8_gram243_run0Rows.map Grid.ofRows
private theorem box27031_8_gram243_run0_eq : (box27031_8_gram242_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97142a0a470a430a130713021309174a370327073407140)) = box27031_8_gram243_run0 := by decide +kernel

private theorem box27031_8_gram243_run : box27031_8_gram242_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97142a0a470a430a130713021309174a370327073407140) = box27031_8_gram243_run0 :=
  box27031_8_gram243_run0_eq

def box27031_8_gram243 : Tree 12 := .close 15 0x7420429792a1a97142a0a470a430a130713021309174a370327073407140
private theorem box27031_8_gram243_checked : box27031_8_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram242_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram243_run (by decide +kernel)

private def box27031_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram242_right.bind (run row27031Orientation.signs 13 0x927492a1a97142a0a470a430a13021309174a370327073407140))).map Grid.toRows)
private def box27031_8_gram244_run0 : Option (Grid 12) := box27031_8_gram244_run0Rows.map Grid.ofRows
private theorem box27031_8_gram244_run0_eq : (box27031_8_gram242_right.bind (run row27031Orientation.signs 13 0x927492a1a97142a0a470a430a13021309174a370327073407140)) = box27031_8_gram244_run0 := by decide +kernel

private theorem box27031_8_gram244_run : box27031_8_gram242_right.bind (run row27031Orientation.signs 13 0x927492a1a97142a0a470a430a13021309174a370327073407140) = box27031_8_gram244_run0 :=
  box27031_8_gram244_run0_eq

def box27031_8_gram244 : Tree 12 := .close 13 0x927492a1a97142a0a470a430a13021309174a370327073407140
private theorem box27031_8_gram244_checked : box27031_8_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram242_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram244_run (by decide +kernel)

def box27031_8_gram242 : Tree 12 := .split 4 0x7130a27073407320 4 7 (-137782141837352) box27031_8_gram243 box27031_8_gram244
private theorem box27031_8_gram242_checked : box27031_8_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram238_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram242_run box27031_8_gram242_left_eq box27031_8_gram242_right_eq box27031_8_gram243_checked box27031_8_gram244_checked

def box27031_8_gram238 : Tree 12 := .split 1 0xa430 0 7 (137782141837352) box27031_8_gram239 box27031_8_gram242
private theorem box27031_8_gram238_checked : box27031_8_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram230_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram238_run box27031_8_gram238_left_eq box27031_8_gram238_right_eq box27031_8_gram239_checked box27031_8_gram242_checked

def box27031_8_gram230 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram231 box27031_8_gram238
private theorem box27031_8_gram230_checked : box27031_8_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram216_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram230_run box27031_8_gram230_left_eq box27031_8_gram230_right_eq box27031_8_gram231_checked box27031_8_gram238_checked

def box27031_8_gram216 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram217 box27031_8_gram230
private theorem box27031_8_gram216_checked : box27031_8_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram216_run box27031_8_gram216_left_eq box27031_8_gram216_right_eq box27031_8_gram217_checked box27031_8_gram230_checked

private def box27031_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram215_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram245_run0 : Option (Grid 12) := box27031_8_gram245_run0Rows.map Grid.ofRows
private theorem box27031_8_gram245_run0_eq : (box27031_8_gram215_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram245_run0 := by decide +kernel

private theorem box27031_8_gram245_run : box27031_8_gram215_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram245_run0 :=
  box27031_8_gram245_run0_eq

private def box27031_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram245_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram245_left : Option (Grid 12) := box27031_8_gram245_leftRows.map Grid.ofRows
private theorem box27031_8_gram245_left_eq : splitChild? row27031Orientation.signs box27031_8_gram245_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram245_left := by decide +kernel

private def box27031_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram245_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram245_right : Option (Grid 12) := box27031_8_gram245_rightRows.map Grid.ofRows
private theorem box27031_8_gram245_right_eq : splitChild? row27031Orientation.signs box27031_8_gram245_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram245_right := by decide +kernel

private def box27031_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram245_left.bind (run row27031Orientation.signs 29 0x21402130421032104297219792a0a27090727032a9719071923142312130429793749174743132a0a270a34073407130a4977194703232707340))).map Grid.toRows)
private def box27031_8_gram246_run0 : Option (Grid 12) := box27031_8_gram246_run0Rows.map Grid.ofRows
private theorem box27031_8_gram246_run0_eq : (box27031_8_gram245_left.bind (run row27031Orientation.signs 29 0x21402130421032104297219792a0a27090727032a9719071923142312130429793749174743132a0a270a34073407130a4977194703232707340)) = box27031_8_gram246_run0 := by decide +kernel

private theorem box27031_8_gram246_run : box27031_8_gram245_left.bind (run row27031Orientation.signs 29 0x21402130421032104297219792a0a27090727032a9719071923142312130429793749174743132a0a270a34073407130a4977194703232707340) = box27031_8_gram246_run0 :=
  box27031_8_gram246_run0_eq

def box27031_8_gram246 : Tree 12 := .close 29 0x21402130421032104297219792a0a27090727032a9719071923142312130429793749174743132a0a270a34073407130a4977194703232707340
private theorem box27031_8_gram246_checked : box27031_8_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram245_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram246_run (by decide +kernel)

private theorem box27031_8_gram247_run : box27031_8_gram245_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram245_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram245_right

private def box27031_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram245_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram247_left : Option (Grid 12) := box27031_8_gram247_leftRows.map Grid.ofRows
private theorem box27031_8_gram247_left_eq : splitChild? row27031Orientation.signs box27031_8_gram245_right 0 0 0 10 (-89367793123185) false = box27031_8_gram247_left := by decide +kernel

private def box27031_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram245_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram247_right : Option (Grid 12) := box27031_8_gram247_rightRows.map Grid.ofRows
private theorem box27031_8_gram247_right_eq : splitChild? row27031Orientation.signs box27031_8_gram245_right 0 0 0 10 (-89367793123185) true = box27031_8_gram247_right := by decide +kernel

private def box27031_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram247_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_8_gram248_run0 : Option (Grid 12) := box27031_8_gram248_run0Rows.map Grid.ofRows
private theorem box27031_8_gram248_run0_eq : (box27031_8_gram247_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_8_gram248_run0 := by decide +kernel

private theorem box27031_8_gram248_run : box27031_8_gram247_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_8_gram248_run0 :=
  box27031_8_gram248_run0_eq

private def box27031_8_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram248_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram248_left : Option (Grid 12) := box27031_8_gram248_leftRows.map Grid.ofRows
private theorem box27031_8_gram248_left_eq : splitChild? row27031Orientation.signs box27031_8_gram248_run0 0 0 0 7 (184002584813056) false = box27031_8_gram248_left := by decide +kernel

private def box27031_8_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram248_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram248_right : Option (Grid 12) := box27031_8_gram248_rightRows.map Grid.ofRows
private theorem box27031_8_gram248_right_eq : splitChild? row27031Orientation.signs box27031_8_gram248_run0 0 0 0 7 (184002584813056) true = box27031_8_gram248_right := by decide +kernel

private def box27031_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram248_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270))).map Grid.toRows)
private def box27031_8_gram249_run0 : Option (Grid 12) := box27031_8_gram249_run0Rows.map Grid.ofRows
private theorem box27031_8_gram249_run0_eq : (box27031_8_gram248_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270)) = box27031_8_gram249_run0 := by decide +kernel

private theorem box27031_8_gram249_run : box27031_8_gram248_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270) = box27031_8_gram249_run0 :=
  box27031_8_gram249_run0_eq

private def box27031_8_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram249_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram249_left : Option (Grid 12) := box27031_8_gram249_leftRows.map Grid.ofRows
private theorem box27031_8_gram249_left_eq : splitChild? row27031Orientation.signs box27031_8_gram249_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram249_left := by decide +kernel

private def box27031_8_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram249_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram249_right : Option (Grid 12) := box27031_8_gram249_rightRows.map Grid.ofRows
private theorem box27031_8_gram249_right_eq : splitChild? row27031Orientation.signs box27031_8_gram249_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram249_right := by decide +kernel

private def box27031_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140))).map Grid.toRows)
private def box27031_8_gram250_run0 : Option (Grid 12) := box27031_8_gram250_run0Rows.map Grid.ofRows
private theorem box27031_8_gram250_run0_eq : (box27031_8_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140)) = box27031_8_gram250_run0 := by decide +kernel

private theorem box27031_8_gram250_run : box27031_8_gram249_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140) = box27031_8_gram250_run0 :=
  box27031_8_gram250_run0_eq

def box27031_8_gram250 : Tree 12 := .close 13 0x432121402130429792a1a97142a032a0a340a497719491747140
private theorem box27031_8_gram250_checked : box27031_8_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram249_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram250_run (by decide +kernel)

private def box27031_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram249_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140))).map Grid.toRows)
private def box27031_8_gram251_run0 : Option (Grid 12) := box27031_8_gram251_run0Rows.map Grid.ofRows
private theorem box27031_8_gram251_run0_eq : (box27031_8_gram249_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140)) = box27031_8_gram251_run0 := by decide +kernel

private theorem box27031_8_gram251_run : box27031_8_gram249_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140) = box27031_8_gram251_run0 :=
  box27031_8_gram251_run0_eq

def box27031_8_gram251 : Tree 12 := .close 9 0xa0949074907292a1a971a4709174a4717140
private theorem box27031_8_gram251_checked : box27031_8_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram249_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram251_run (by decide +kernel)

def box27031_8_gram249 : Tree 12 := .split 6 0x213032a0a430a130a320a270 4 7 (-137782141837352) box27031_8_gram250 box27031_8_gram251
private theorem box27031_8_gram249_checked : box27031_8_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram248_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram249_run box27031_8_gram249_left_eq box27031_8_gram249_right_eq box27031_8_gram250_checked box27031_8_gram251_checked

private def box27031_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320))).map Grid.toRows)
private def box27031_8_gram252_run0 : Option (Grid 12) := box27031_8_gram252_run0Rows.map Grid.ofRows
private theorem box27031_8_gram252_run0_eq : (box27031_8_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320)) = box27031_8_gram252_run0 := by decide +kernel

private theorem box27031_8_gram252_run : box27031_8_gram248_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320) = box27031_8_gram252_run0 :=
  box27031_8_gram252_run0_eq

private def box27031_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram252_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram252_left : Option (Grid 12) := box27031_8_gram252_leftRows.map Grid.ofRows
private theorem box27031_8_gram252_left_eq : splitChild? row27031Orientation.signs box27031_8_gram252_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram252_left := by decide +kernel

private def box27031_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram252_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram252_right : Option (Grid 12) := box27031_8_gram252_rightRows.map Grid.ofRows
private theorem box27031_8_gram252_right_eq : splitChild? row27031Orientation.signs box27031_8_gram252_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram252_right := by decide +kernel

private def box27031_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram252_left.bind (run row27031Orientation.signs 17 0x70437492927192314231327073407130213032109374917421737143703273407140))).map Grid.toRows)
private def box27031_8_gram253_run0 : Option (Grid 12) := box27031_8_gram253_run0Rows.map Grid.ofRows
private theorem box27031_8_gram253_run0_eq : (box27031_8_gram252_left.bind (run row27031Orientation.signs 17 0x70437492927192314231327073407130213032109374917421737143703273407140)) = box27031_8_gram253_run0 := by decide +kernel

private theorem box27031_8_gram253_run : box27031_8_gram252_left.bind (run row27031Orientation.signs 17 0x70437492927192314231327073407130213032109374917421737143703273407140) = box27031_8_gram253_run0 :=
  box27031_8_gram253_run0_eq

def box27031_8_gram253 : Tree 12 := .close 17 0x70437492927192314231327073407130213032109374917421737143703273407140
private theorem box27031_8_gram253_checked : box27031_8_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram252_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram253_run (by decide +kernel)

private def box27031_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_8_gram254_run0 : Option (Grid 12) := box27031_8_gram254_run0Rows.map Grid.ofRows
private theorem box27031_8_gram254_run0_eq : (box27031_8_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_8_gram254_run0 := by decide +kernel

private theorem box27031_8_gram254_run : box27031_8_gram252_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_8_gram254_run0 :=
  box27031_8_gram254_run0_eq

def box27031_8_gram254 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_8_gram254_checked : box27031_8_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram252_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram254_run (by decide +kernel)

def box27031_8_gram252 : Tree 12 := .split 9 0x42a0a430a1302130a320a270327073407320 4 7 (-137782141837352) box27031_8_gram253 box27031_8_gram254
private theorem box27031_8_gram252_checked : box27031_8_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram248_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram252_run box27031_8_gram252_left_eq box27031_8_gram252_right_eq box27031_8_gram253_checked box27031_8_gram254_checked

def box27031_8_gram248 : Tree 12 := .split 1 0xa310 0 7 (184002584813056) box27031_8_gram249 box27031_8_gram252
private theorem box27031_8_gram248_checked : box27031_8_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram248_run box27031_8_gram248_left_eq box27031_8_gram248_right_eq box27031_8_gram249_checked box27031_8_gram252_checked

private def box27031_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_8_gram255_run0 : Option (Grid 12) := box27031_8_gram255_run0Rows.map Grid.ofRows
private theorem box27031_8_gram255_run0_eq : (box27031_8_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_8_gram255_run0 := by decide +kernel

private theorem box27031_8_gram255_run : box27031_8_gram247_right.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_8_gram255_run0 :=
  box27031_8_gram255_run0_eq

private def box27031_8_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram255_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram255_left : Option (Grid 12) := box27031_8_gram255_leftRows.map Grid.ofRows
private theorem box27031_8_gram255_left_eq : splitChild? row27031Orientation.signs box27031_8_gram255_run0 0 0 0 7 (184002584813056) false = box27031_8_gram255_left := by decide +kernel

private def box27031_8_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram255_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram255_right : Option (Grid 12) := box27031_8_gram255_rightRows.map Grid.ofRows
private theorem box27031_8_gram255_right_eq : splitChild? row27031Orientation.signs box27031_8_gram255_run0 0 0 0 7 (184002584813056) true = box27031_8_gram255_right := by decide +kernel

private def box27031_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram255_left.bind (run row27031Orientation.signs 5 0x2130a130a27032707340))).map Grid.toRows)
private def box27031_8_gram256_run0 : Option (Grid 12) := box27031_8_gram256_run0Rows.map Grid.ofRows
private theorem box27031_8_gram256_run0_eq : (box27031_8_gram255_left.bind (run row27031Orientation.signs 5 0x2130a130a27032707340)) = box27031_8_gram256_run0 := by decide +kernel

private theorem box27031_8_gram256_run : box27031_8_gram255_left.bind (run row27031Orientation.signs 5 0x2130a130a27032707340) = box27031_8_gram256_run0 :=
  box27031_8_gram256_run0_eq

private def box27031_8_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram256_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram256_left : Option (Grid 12) := box27031_8_gram256_leftRows.map Grid.ofRows
private theorem box27031_8_gram256_left_eq : splitChild? row27031Orientation.signs box27031_8_gram256_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram256_left := by decide +kernel

private def box27031_8_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram256_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram256_right : Option (Grid 12) := box27031_8_gram256_rightRows.map Grid.ofRows
private theorem box27031_8_gram256_right_eq : splitChild? row27031Orientation.signs box27031_8_gram256_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram256_right := by decide +kernel

private def box27031_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_8_gram257_run0 : Option (Grid 12) := box27031_8_gram257_run0Rows.map Grid.ofRows
private theorem box27031_8_gram257_run0_eq : (box27031_8_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140)) = box27031_8_gram257_run0 := by decide +kernel

private theorem box27031_8_gram257_run : box27031_8_gram256_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140) = box27031_8_gram257_run0 :=
  box27031_8_gram257_run0_eq

def box27031_8_gram257 : Tree 12 := .close 13 0x42104297219792a1a97142312130917432a0a3407194a4707140
private theorem box27031_8_gram257_checked : box27031_8_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram256_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram257_run (by decide +kernel)

private def box27031_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram256_right.bind (run row27031Orientation.signs 12 0xa0949074907292a1a971a470a430a1309174a37073407140))).map Grid.toRows)
private def box27031_8_gram258_run0 : Option (Grid 12) := box27031_8_gram258_run0Rows.map Grid.ofRows
private theorem box27031_8_gram258_run0_eq : (box27031_8_gram256_right.bind (run row27031Orientation.signs 12 0xa0949074907292a1a971a470a430a1309174a37073407140)) = box27031_8_gram258_run0 := by decide +kernel

private theorem box27031_8_gram258_run : box27031_8_gram256_right.bind (run row27031Orientation.signs 12 0xa0949074907292a1a971a470a430a1309174a37073407140) = box27031_8_gram258_run0 :=
  box27031_8_gram258_run0_eq

def box27031_8_gram258 : Tree 12 := .close 12 0xa0949074907292a1a971a470a430a1309174a37073407140
private theorem box27031_8_gram258_checked : box27031_8_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram256_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram258_run (by decide +kernel)

def box27031_8_gram256 : Tree 12 := .split 5 0x2130a130a27032707340 4 7 (-137782141837352) box27031_8_gram257 box27031_8_gram258
private theorem box27031_8_gram256_checked : box27031_8_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram255_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram256_run box27031_8_gram256_left_eq box27031_8_gram256_right_eq box27031_8_gram257_checked box27031_8_gram258_checked

private def box27031_8_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram255_right.bind (run row27031Orientation.signs 11 0x2130917470a232a0a270a34071309374a47073407320))).map Grid.toRows)
private def box27031_8_gram259_run0 : Option (Grid 12) := box27031_8_gram259_run0Rows.map Grid.ofRows
private theorem box27031_8_gram259_run0_eq : (box27031_8_gram255_right.bind (run row27031Orientation.signs 11 0x2130917470a232a0a270a34071309374a47073407320)) = box27031_8_gram259_run0 := by decide +kernel

private theorem box27031_8_gram259_run : box27031_8_gram255_right.bind (run row27031Orientation.signs 11 0x2130917470a232a0a270a34071309374a47073407320) = box27031_8_gram259_run0 :=
  box27031_8_gram259_run0_eq

private def box27031_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram259_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram259_left : Option (Grid 12) := box27031_8_gram259_leftRows.map Grid.ofRows
private theorem box27031_8_gram259_left_eq : splitChild? row27031Orientation.signs box27031_8_gram259_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram259_left := by decide +kernel

private def box27031_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram259_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram259_right : Option (Grid 12) := box27031_8_gram259_rightRows.map Grid.ofRows
private theorem box27031_8_gram259_right_eq : splitChild? row27031Orientation.signs box27031_8_gram259_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram259_right := by decide +kernel

private def box27031_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram259_left.bind (run row27031Orientation.signs 19 0x74929271743192317130213032104297719491744273217371437032923132a0a37073407140))).map Grid.toRows)
private def box27031_8_gram260_run0 : Option (Grid 12) := box27031_8_gram260_run0Rows.map Grid.ofRows
private theorem box27031_8_gram260_run0_eq : (box27031_8_gram259_left.bind (run row27031Orientation.signs 19 0x74929271743192317130213032104297719491744273217371437032923132a0a37073407140)) = box27031_8_gram260_run0 := by decide +kernel

private theorem box27031_8_gram260_run : box27031_8_gram259_left.bind (run row27031Orientation.signs 19 0x74929271743192317130213032104297719491744273217371437032923132a0a37073407140) = box27031_8_gram260_run0 :=
  box27031_8_gram260_run0_eq

def box27031_8_gram260 : Tree 12 := .close 19 0x74929271743192317130213032104297719491744273217371437032923132a0a37073407140
private theorem box27031_8_gram260_checked : box27031_8_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram259_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram260_run (by decide +kernel)

private def box27031_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231423193749174))).map Grid.toRows)
private def box27031_8_gram261_run0 : Option (Grid 12) := box27031_8_gram261_run0Rows.map Grid.ofRows
private theorem box27031_8_gram261_run0_eq : (box27031_8_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231423193749174)) = box27031_8_gram261_run0 := by decide +kernel

private theorem box27031_8_gram261_run : box27031_8_gram259_right.bind (run row27031Orientation.signs 7 0x4210429721979231423193749174) = box27031_8_gram261_run0 :=
  box27031_8_gram261_run0_eq

def box27031_8_gram261 : Tree 12 := .close 7 0x4210429721979231423193749174
private theorem box27031_8_gram261_checked : box27031_8_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram259_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram261_run (by decide +kernel)

def box27031_8_gram259 : Tree 12 := .split 11 0x2130917470a232a0a270a34071309374a47073407320 4 7 (-137782141837352) box27031_8_gram260 box27031_8_gram261
private theorem box27031_8_gram259_checked : box27031_8_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram255_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram259_run box27031_8_gram259_left_eq box27031_8_gram259_right_eq box27031_8_gram260_checked box27031_8_gram261_checked

def box27031_8_gram255 : Tree 12 := .split 3 0x423032a0a270 0 7 (184002584813056) box27031_8_gram256 box27031_8_gram259
private theorem box27031_8_gram255_checked : box27031_8_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram247_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram255_run box27031_8_gram255_left_eq box27031_8_gram255_right_eq box27031_8_gram256_checked box27031_8_gram259_checked

def box27031_8_gram247 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram248 box27031_8_gram255
private theorem box27031_8_gram247_checked : box27031_8_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram245_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram247_run box27031_8_gram247_left_eq box27031_8_gram247_right_eq box27031_8_gram248_checked box27031_8_gram255_checked

def box27031_8_gram245 : Tree 12 := .split 1 0x7320 4 7 (-160892363325204) box27031_8_gram246 box27031_8_gram247
private theorem box27031_8_gram245_checked : box27031_8_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram215_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram245_run box27031_8_gram245_left_eq box27031_8_gram245_right_eq box27031_8_gram246_checked box27031_8_gram247_checked

def box27031_8_gram215 : Tree 12 := .split 1 0xa130 0 7 (160892363325204) box27031_8_gram216 box27031_8_gram245
private theorem box27031_8_gram215_checked : box27031_8_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram214_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram215_run box27031_8_gram215_left_eq box27031_8_gram215_right_eq box27031_8_gram216_checked box27031_8_gram245_checked

private theorem box27031_8_gram262_run : box27031_8_gram214_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram214_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram214_right

private def box27031_8_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram214_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram262_left : Option (Grid 12) := box27031_8_gram262_leftRows.map Grid.ofRows
private theorem box27031_8_gram262_left_eq : splitChild? row27031Orientation.signs box27031_8_gram214_right 0 0 0 7 (160892363325204) false = box27031_8_gram262_left := by decide +kernel

private def box27031_8_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram214_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram262_right : Option (Grid 12) := box27031_8_gram262_rightRows.map Grid.ofRows
private theorem box27031_8_gram262_right_eq : splitChild? row27031Orientation.signs box27031_8_gram214_right 0 0 0 7 (160892363325204) true = box27031_8_gram262_right := by decide +kernel

private def box27031_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram262_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_8_gram263_run0 : Option (Grid 12) := box27031_8_gram263_run0Rows.map Grid.ofRows
private theorem box27031_8_gram263_run0_eq : (box27031_8_gram262_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_8_gram263_run0 := by decide +kernel

private theorem box27031_8_gram263_run : box27031_8_gram262_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_8_gram263_run0 :=
  box27031_8_gram263_run0_eq

private def box27031_8_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram263_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram263_left : Option (Grid 12) := box27031_8_gram263_leftRows.map Grid.ofRows
private theorem box27031_8_gram263_left_eq : splitChild? row27031Orientation.signs box27031_8_gram263_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram263_left := by decide +kernel

private def box27031_8_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram263_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram263_right : Option (Grid 12) := box27031_8_gram263_rightRows.map Grid.ofRows
private theorem box27031_8_gram263_right_eq : splitChild? row27031Orientation.signs box27031_8_gram263_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram263_right := by decide +kernel

private def box27031_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram263_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_8_gram264_run0 : Option (Grid 12) := box27031_8_gram264_run0Rows.map Grid.ofRows
private theorem box27031_8_gram264_run0_eq : (box27031_8_gram263_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_8_gram264_run0 := by decide +kernel

private theorem box27031_8_gram264_run : box27031_8_gram263_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_8_gram264_run0 :=
  box27031_8_gram264_run0_eq

private def box27031_8_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram264_run0 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram264_left : Option (Grid 12) := box27031_8_gram264_leftRows.map Grid.ofRows
private theorem box27031_8_gram264_left_eq : splitChild? row27031Orientation.signs box27031_8_gram264_run0 0 0 0 10 (-42269787852095) false = box27031_8_gram264_left := by decide +kernel

private def box27031_8_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram264_run0 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram264_right : Option (Grid 12) := box27031_8_gram264_rightRows.map Grid.ofRows
private theorem box27031_8_gram264_right_eq : splitChild? row27031Orientation.signs box27031_8_gram264_run0 0 0 0 10 (-42269787852095) true = box27031_8_gram264_right := by decide +kernel

private def box27031_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram264_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_8_gram265_run0 : Option (Grid 12) := box27031_8_gram265_run0Rows.map Grid.ofRows
private theorem box27031_8_gram265_run0_eq : (box27031_8_gram264_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_8_gram265_run0 := by decide +kernel

private theorem box27031_8_gram265_run : box27031_8_gram264_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_8_gram265_run0 :=
  box27031_8_gram265_run0_eq

private def box27031_8_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram265_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram265_left : Option (Grid 12) := box27031_8_gram265_leftRows.map Grid.ofRows
private theorem box27031_8_gram265_left_eq : splitChild? row27031Orientation.signs box27031_8_gram265_run0 0 0 0 7 (137782141837352) false = box27031_8_gram265_left := by decide +kernel

private def box27031_8_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram265_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram265_right : Option (Grid 12) := box27031_8_gram265_rightRows.map Grid.ofRows
private theorem box27031_8_gram265_right_eq : splitChild? row27031Orientation.signs box27031_8_gram265_run0 0 0 0 7 (137782141837352) true = box27031_8_gram265_right := by decide +kernel

private def box27031_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram265_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_8_gram266_run0 : Option (Grid 12) := box27031_8_gram266_run0Rows.map Grid.ofRows
private theorem box27031_8_gram266_run0_eq : (box27031_8_gram265_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_8_gram266_run0 := by decide +kernel

private theorem box27031_8_gram266_run : box27031_8_gram265_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_8_gram266_run0 :=
  box27031_8_gram266_run0_eq

private def box27031_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram266_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram266_left : Option (Grid 12) := box27031_8_gram266_leftRows.map Grid.ofRows
private theorem box27031_8_gram266_left_eq : splitChild? row27031Orientation.signs box27031_8_gram266_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram266_left := by decide +kernel

private def box27031_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram266_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram266_right : Option (Grid 12) := box27031_8_gram266_rightRows.map Grid.ofRows
private theorem box27031_8_gram266_right_eq : splitChild? row27031Orientation.signs box27031_8_gram266_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram266_right := by decide +kernel

private def box27031_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram266_left.bind (run row27031Orientation.signs 16 0x904393729072934192a090a491749072a971907132a0a340a497719473407140))).map Grid.toRows)
private def box27031_8_gram267_run0 : Option (Grid 12) := box27031_8_gram267_run0Rows.map Grid.ofRows
private theorem box27031_8_gram267_run0_eq : (box27031_8_gram266_left.bind (run row27031Orientation.signs 16 0x904393729072934192a090a491749072a971907132a0a340a497719473407140)) = box27031_8_gram267_run0 := by decide +kernel

private theorem box27031_8_gram267_run : box27031_8_gram266_left.bind (run row27031Orientation.signs 16 0x904393729072934192a090a491749072a971907132a0a340a497719473407140) = box27031_8_gram267_run0 :=
  box27031_8_gram267_run0_eq

def box27031_8_gram267 : Tree 12 := .close 16 0x904393729072934192a090a491749072a971907132a0a340a497719473407140
private theorem box27031_8_gram267_checked : box27031_8_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram266_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram267_run (by decide +kernel)

private def box27031_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram266_right.bind (run row27031Orientation.signs 6 0x907292a090a4a9749071a470))).map Grid.toRows)
private def box27031_8_gram268_run0 : Option (Grid 12) := box27031_8_gram268_run0Rows.map Grid.ofRows
private theorem box27031_8_gram268_run0_eq : (box27031_8_gram266_right.bind (run row27031Orientation.signs 6 0x907292a090a4a9749071a470)) = box27031_8_gram268_run0 := by decide +kernel

private theorem box27031_8_gram268_run : box27031_8_gram266_right.bind (run row27031Orientation.signs 6 0x907292a090a4a9749071a470) = box27031_8_gram268_run0 :=
  box27031_8_gram268_run0_eq

def box27031_8_gram268 : Tree 12 := .close 6 0x907292a090a4a9749071a470
private theorem box27031_8_gram268_checked : box27031_8_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram266_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram268_run (by decide +kernel)

def box27031_8_gram266 : Tree 12 := .split 1 0xa270 4 7 (-184002584813056) box27031_8_gram267 box27031_8_gram268
private theorem box27031_8_gram266_checked : box27031_8_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram266_run box27031_8_gram266_left_eq box27031_8_gram266_right_eq box27031_8_gram267_checked box27031_8_gram268_checked

private def box27031_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram265_right.bind (run row27031Orientation.signs 24 0x21402130429792a4214332a0a340a420429792a09072a97192a0a1309072a9719071a34092a79174a97142a0a2707140))).map Grid.toRows)
private def box27031_8_gram269_run0 : Option (Grid 12) := box27031_8_gram269_run0Rows.map Grid.ofRows
private theorem box27031_8_gram269_run0_eq : (box27031_8_gram265_right.bind (run row27031Orientation.signs 24 0x21402130429792a4214332a0a340a420429792a09072a97192a0a1309072a9719071a34092a79174a97142a0a2707140)) = box27031_8_gram269_run0 := by decide +kernel

private theorem box27031_8_gram269_run : box27031_8_gram265_right.bind (run row27031Orientation.signs 24 0x21402130429792a4214332a0a340a420429792a09072a97192a0a1309072a9719071a34092a79174a97142a0a2707140) = box27031_8_gram269_run0 :=
  box27031_8_gram269_run0_eq

def box27031_8_gram269 : Tree 12 := .close 24 0x21402130429792a4214332a0a340a420429792a09072a97192a0a1309072a9719071a34092a79174a97142a0a2707140
private theorem box27031_8_gram269_checked : box27031_8_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram265_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram269_run (by decide +kernel)

def box27031_8_gram265 : Tree 12 := .split 2 0xa430a130 0 7 (137782141837352) box27031_8_gram266 box27031_8_gram269
private theorem box27031_8_gram265_checked : box27031_8_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram264_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram265_run box27031_8_gram265_left_eq box27031_8_gram265_right_eq box27031_8_gram266_checked box27031_8_gram269_checked

private def box27031_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram264_right.bind (run row27031Orientation.signs 2 0xa340a430))).map Grid.toRows)
private def box27031_8_gram270_run0 : Option (Grid 12) := box27031_8_gram270_run0Rows.map Grid.ofRows
private theorem box27031_8_gram270_run0_eq : (box27031_8_gram264_right.bind (run row27031Orientation.signs 2 0xa340a430)) = box27031_8_gram270_run0 := by decide +kernel

private theorem box27031_8_gram270_run : box27031_8_gram264_right.bind (run row27031Orientation.signs 2 0xa340a430) = box27031_8_gram270_run0 :=
  box27031_8_gram270_run0_eq

private def box27031_8_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram270_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram270_left : Option (Grid 12) := box27031_8_gram270_leftRows.map Grid.ofRows
private theorem box27031_8_gram270_left_eq : splitChild? row27031Orientation.signs box27031_8_gram270_run0 0 0 0 7 (137782141837352) false = box27031_8_gram270_left := by decide +kernel

private def box27031_8_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram270_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram270_right : Option (Grid 12) := box27031_8_gram270_rightRows.map Grid.ofRows
private theorem box27031_8_gram270_right_eq : splitChild? row27031Orientation.signs box27031_8_gram270_run0 0 0 0 7 (137782141837352) true = box27031_8_gram270_right := by decide +kernel

private def box27031_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram270_left.bind (run row27031Orientation.signs 2 0x32a0a270))).map Grid.toRows)
private def box27031_8_gram271_run0 : Option (Grid 12) := box27031_8_gram271_run0Rows.map Grid.ofRows
private theorem box27031_8_gram271_run0_eq : (box27031_8_gram270_left.bind (run row27031Orientation.signs 2 0x32a0a270)) = box27031_8_gram271_run0 := by decide +kernel

private theorem box27031_8_gram271_run : box27031_8_gram270_left.bind (run row27031Orientation.signs 2 0x32a0a270) = box27031_8_gram271_run0 :=
  box27031_8_gram271_run0_eq

private def box27031_8_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram271_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram271_left : Option (Grid 12) := box27031_8_gram271_leftRows.map Grid.ofRows
private theorem box27031_8_gram271_left_eq : splitChild? row27031Orientation.signs box27031_8_gram271_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram271_left := by decide +kernel

private def box27031_8_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram271_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram271_right : Option (Grid 12) := box27031_8_gram271_rightRows.map Grid.ofRows
private theorem box27031_8_gram271_right_eq : splitChild? row27031Orientation.signs box27031_8_gram271_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram271_right := by decide +kernel

private def box27031_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram271_left.bind (run row27031Orientation.signs 8 0xa094907292a0a97090a4a9749071a470))).map Grid.toRows)
private def box27031_8_gram272_run0 : Option (Grid 12) := box27031_8_gram272_run0Rows.map Grid.ofRows
private theorem box27031_8_gram272_run0_eq : (box27031_8_gram271_left.bind (run row27031Orientation.signs 8 0xa094907292a0a97090a4a9749071a470)) = box27031_8_gram272_run0 := by decide +kernel

private theorem box27031_8_gram272_run : box27031_8_gram271_left.bind (run row27031Orientation.signs 8 0xa094907292a0a97090a4a9749071a470) = box27031_8_gram272_run0 :=
  box27031_8_gram272_run0_eq

def box27031_8_gram272 : Tree 12 := .close 8 0xa094907292a0a97090a4a9749071a470
private theorem box27031_8_gram272_checked : box27031_8_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram271_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram272_run (by decide +kernel)

private def box27031_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram271_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140))).map Grid.toRows)
private def box27031_8_gram273_run0 : Option (Grid 12) := box27031_8_gram273_run0Rows.map Grid.ofRows
private theorem box27031_8_gram273_run0_eq : (box27031_8_gram271_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140)) = box27031_8_gram273_run0 := by decide +kernel

private theorem box27031_8_gram273_run : box27031_8_gram271_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140) = box27031_8_gram273_run0 :=
  box27031_8_gram273_run0_eq

def box27031_8_gram273 : Tree 12 := .close 13 0x904393729072934192a0a97090a4a97491749071a47073407140
private theorem box27031_8_gram273_checked : box27031_8_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram273_run (by decide +kernel)

def box27031_8_gram271 : Tree 12 := .split 2 0x32a0a270 4 7 (-184002584813056) box27031_8_gram272 box27031_8_gram273
private theorem box27031_8_gram271_checked : box27031_8_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram270_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram271_run box27031_8_gram271_left_eq box27031_8_gram271_right_eq box27031_8_gram272_checked box27031_8_gram273_checked

private def box27031_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram270_right.bind (run row27031Orientation.signs 11 0xa420429792a0907292a790a4a9749071a470a2707140))).map Grid.toRows)
private def box27031_8_gram274_run0 : Option (Grid 12) := box27031_8_gram274_run0Rows.map Grid.ofRows
private theorem box27031_8_gram274_run0_eq : (box27031_8_gram270_right.bind (run row27031Orientation.signs 11 0xa420429792a0907292a790a4a9749071a470a2707140)) = box27031_8_gram274_run0 := by decide +kernel

private theorem box27031_8_gram274_run : box27031_8_gram270_right.bind (run row27031Orientation.signs 11 0xa420429792a0907292a790a4a9749071a470a2707140) = box27031_8_gram274_run0 :=
  box27031_8_gram274_run0_eq

def box27031_8_gram274 : Tree 12 := .close 11 0xa420429792a0907292a790a4a9749071a470a2707140
private theorem box27031_8_gram274_checked : box27031_8_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram270_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram274_run (by decide +kernel)

def box27031_8_gram270 : Tree 12 := .split 2 0xa340a430 0 7 (137782141837352) box27031_8_gram271 box27031_8_gram274
private theorem box27031_8_gram270_checked : box27031_8_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram264_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram270_run box27031_8_gram270_left_eq box27031_8_gram270_right_eq box27031_8_gram271_checked box27031_8_gram274_checked

def box27031_8_gram264 : Tree 12 := .split 5 0x917442a7a49771947140 0 10 (-42269787852095) box27031_8_gram265 box27031_8_gram270
private theorem box27031_8_gram264_checked : box27031_8_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram263_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram264_run box27031_8_gram264_left_eq box27031_8_gram264_right_eq box27031_8_gram265_checked box27031_8_gram270_checked

private theorem box27031_8_gram275_run : box27031_8_gram263_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram263_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram263_right

private def box27031_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram263_right 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram275_left : Option (Grid 12) := box27031_8_gram275_leftRows.map Grid.ofRows
private theorem box27031_8_gram275_left_eq : splitChild? row27031Orientation.signs box27031_8_gram263_right 0 0 0 10 (-42269787852095) false = box27031_8_gram275_left := by decide +kernel

private def box27031_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram263_right 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram275_right : Option (Grid 12) := box27031_8_gram275_rightRows.map Grid.ofRows
private theorem box27031_8_gram275_right_eq : splitChild? row27031Orientation.signs box27031_8_gram263_right 0 0 0 10 (-42269787852095) true = box27031_8_gram275_right := by decide +kernel

private def box27031_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram275_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram276_run0 : Option (Grid 12) := box27031_8_gram276_run0Rows.map Grid.ofRows
private theorem box27031_8_gram276_run0_eq : (box27031_8_gram275_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram276_run0 := by decide +kernel

private theorem box27031_8_gram276_run : box27031_8_gram275_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram276_run0 :=
  box27031_8_gram276_run0_eq

private def box27031_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram276_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram276_left : Option (Grid 12) := box27031_8_gram276_leftRows.map Grid.ofRows
private theorem box27031_8_gram276_left_eq : splitChild? row27031Orientation.signs box27031_8_gram276_run0 0 0 0 7 (137782141837352) false = box27031_8_gram276_left := by decide +kernel

private def box27031_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram276_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram276_right : Option (Grid 12) := box27031_8_gram276_rightRows.map Grid.ofRows
private theorem box27031_8_gram276_right_eq : splitChild? row27031Orientation.signs box27031_8_gram276_run0 0 0 0 7 (137782141837352) true = box27031_8_gram276_right := by decide +kernel

private def box27031_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram276_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140))).map Grid.toRows)
private def box27031_8_gram277_run0 : Option (Grid 12) := box27031_8_gram277_run0Rows.map Grid.ofRows
private theorem box27031_8_gram277_run0_eq : (box27031_8_gram276_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140)) = box27031_8_gram277_run0 := by decide +kernel

private theorem box27031_8_gram277_run : box27031_8_gram276_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140) = box27031_8_gram277_run0 :=
  box27031_8_gram277_run0_eq

def box27031_8_gram277 : Tree 12 := .close 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140
private theorem box27031_8_gram277_checked : box27031_8_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram276_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram277_run (by decide +kernel)

private def box27031_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram276_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_8_gram278_run0 : Option (Grid 12) := box27031_8_gram278_run0Rows.map Grid.ofRows
private theorem box27031_8_gram278_run0_eq : (box27031_8_gram276_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_8_gram278_run0 := by decide +kernel

private theorem box27031_8_gram278_run : box27031_8_gram276_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_8_gram278_run0 :=
  box27031_8_gram278_run0_eq

private def box27031_8_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram278_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram278_left : Option (Grid 12) := box27031_8_gram278_leftRows.map Grid.ofRows
private theorem box27031_8_gram278_left_eq : splitChild? row27031Orientation.signs box27031_8_gram278_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram278_left := by decide +kernel

private def box27031_8_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram278_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram278_right : Option (Grid 12) := box27031_8_gram278_rightRows.map Grid.ofRows
private theorem box27031_8_gram278_right_eq : splitChild? row27031Orientation.signs box27031_8_gram278_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram278_right := by decide +kernel

private def box27031_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram278_left.bind (run row27031Orientation.signs 5 0x429742a092a7a974a470))).map Grid.toRows)
private def box27031_8_gram279_run0 : Option (Grid 12) := box27031_8_gram279_run0Rows.map Grid.ofRows
private theorem box27031_8_gram279_run0_eq : (box27031_8_gram278_left.bind (run row27031Orientation.signs 5 0x429742a092a7a974a470)) = box27031_8_gram279_run0 := by decide +kernel

private theorem box27031_8_gram279_run : box27031_8_gram278_left.bind (run row27031Orientation.signs 5 0x429742a092a7a974a470) = box27031_8_gram279_run0 :=
  box27031_8_gram279_run0_eq

def box27031_8_gram279 : Tree 12 := .close 5 0x429742a092a7a974a470
private theorem box27031_8_gram279_checked : box27031_8_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram278_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram279_run (by decide +kernel)

private def box27031_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram278_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_8_gram280_run0 : Option (Grid 12) := box27031_8_gram280_run0Rows.map Grid.ofRows
private theorem box27031_8_gram280_run0_eq : (box27031_8_gram278_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_8_gram280_run0 := by decide +kernel

private theorem box27031_8_gram280_run : box27031_8_gram278_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_8_gram280_run0 :=
  box27031_8_gram280_run0_eq

def box27031_8_gram280 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_8_gram280_checked : box27031_8_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram278_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram280_run (by decide +kernel)

def box27031_8_gram278 : Tree 12 := .split 1 0xa270 4 7 (-137782141837352) box27031_8_gram279 box27031_8_gram280
private theorem box27031_8_gram278_checked : box27031_8_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram276_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram278_run box27031_8_gram278_left_eq box27031_8_gram278_right_eq box27031_8_gram279_checked box27031_8_gram280_checked

def box27031_8_gram276 : Tree 12 := .split 1 0xa430 0 7 (137782141837352) box27031_8_gram277 box27031_8_gram278
private theorem box27031_8_gram276_checked : box27031_8_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram275_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram276_run box27031_8_gram276_left_eq box27031_8_gram276_right_eq box27031_8_gram277_checked box27031_8_gram278_checked

private def box27031_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram275_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram281_run0 : Option (Grid 12) := box27031_8_gram281_run0Rows.map Grid.ofRows
private theorem box27031_8_gram281_run0_eq : (box27031_8_gram275_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram281_run0 := by decide +kernel

private theorem box27031_8_gram281_run : box27031_8_gram275_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram281_run0 :=
  box27031_8_gram281_run0_eq

private def box27031_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram281_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram281_left : Option (Grid 12) := box27031_8_gram281_leftRows.map Grid.ofRows
private theorem box27031_8_gram281_left_eq : splitChild? row27031Orientation.signs box27031_8_gram281_run0 0 0 0 7 (137782141837352) false = box27031_8_gram281_left := by decide +kernel

private def box27031_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram281_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram281_right : Option (Grid 12) := box27031_8_gram281_rightRows.map Grid.ofRows
private theorem box27031_8_gram281_right_eq : splitChild? row27031Orientation.signs box27031_8_gram281_run0 0 0 0 7 (137782141837352) true = box27031_8_gram281_right := by decide +kernel

private def box27031_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram281_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340))).map Grid.toRows)
private def box27031_8_gram282_run0 : Option (Grid 12) := box27031_8_gram282_run0Rows.map Grid.ofRows
private theorem box27031_8_gram282_run0_eq : (box27031_8_gram281_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340)) = box27031_8_gram282_run0 := by decide +kernel

private theorem box27031_8_gram282_run : box27031_8_gram281_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340) = box27031_8_gram282_run0 :=
  box27031_8_gram282_run0_eq

def box27031_8_gram282 : Tree 12 := .close 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340
private theorem box27031_8_gram282_checked : box27031_8_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram281_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram282_run (by decide +kernel)

private def box27031_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram281_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_8_gram283_run0 : Option (Grid 12) := box27031_8_gram283_run0Rows.map Grid.ofRows
private theorem box27031_8_gram283_run0_eq : (box27031_8_gram281_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_8_gram283_run0 := by decide +kernel

private theorem box27031_8_gram283_run : box27031_8_gram281_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_8_gram283_run0 :=
  box27031_8_gram283_run0_eq

private def box27031_8_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram283_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram283_left : Option (Grid 12) := box27031_8_gram283_leftRows.map Grid.ofRows
private theorem box27031_8_gram283_left_eq : splitChild? row27031Orientation.signs box27031_8_gram283_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram283_left := by decide +kernel

private def box27031_8_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram283_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram283_right : Option (Grid 12) := box27031_8_gram283_rightRows.map Grid.ofRows
private theorem box27031_8_gram283_right_eq : splitChild? row27031Orientation.signs box27031_8_gram283_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram283_right := by decide +kernel

private def box27031_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram283_left.bind (run row27031Orientation.signs 8 0xa0949074907292a092a790a7a974a470))).map Grid.toRows)
private def box27031_8_gram284_run0 : Option (Grid 12) := box27031_8_gram284_run0Rows.map Grid.ofRows
private theorem box27031_8_gram284_run0_eq : (box27031_8_gram283_left.bind (run row27031Orientation.signs 8 0xa0949074907292a092a790a7a974a470)) = box27031_8_gram284_run0 := by decide +kernel

private theorem box27031_8_gram284_run : box27031_8_gram283_left.bind (run row27031Orientation.signs 8 0xa0949074907292a092a790a7a974a470) = box27031_8_gram284_run0 :=
  box27031_8_gram284_run0_eq

def box27031_8_gram284 : Tree 12 := .close 8 0xa0949074907292a092a790a7a974a470
private theorem box27031_8_gram284_checked : box27031_8_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram283_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram284_run (by decide +kernel)

private def box27031_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram283_right.bind (run row27031Orientation.signs 5 0x72404297927442a0a470))).map Grid.toRows)
private def box27031_8_gram285_run0 : Option (Grid 12) := box27031_8_gram285_run0Rows.map Grid.ofRows
private theorem box27031_8_gram285_run0_eq : (box27031_8_gram283_right.bind (run row27031Orientation.signs 5 0x72404297927442a0a470)) = box27031_8_gram285_run0 := by decide +kernel

private theorem box27031_8_gram285_run : box27031_8_gram283_right.bind (run row27031Orientation.signs 5 0x72404297927442a0a470) = box27031_8_gram285_run0 :=
  box27031_8_gram285_run0_eq

def box27031_8_gram285 : Tree 12 := .close 5 0x72404297927442a0a470
private theorem box27031_8_gram285_checked : box27031_8_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram283_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram285_run (by decide +kernel)

def box27031_8_gram283 : Tree 12 := .split 1 0xa270 4 7 (-137782141837352) box27031_8_gram284 box27031_8_gram285
private theorem box27031_8_gram283_checked : box27031_8_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram281_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram283_run box27031_8_gram283_left_eq box27031_8_gram283_right_eq box27031_8_gram284_checked box27031_8_gram285_checked

def box27031_8_gram281 : Tree 12 := .split 1 0xa430 0 7 (137782141837352) box27031_8_gram282 box27031_8_gram283
private theorem box27031_8_gram281_checked : box27031_8_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram275_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram281_run box27031_8_gram281_left_eq box27031_8_gram281_right_eq box27031_8_gram282_checked box27031_8_gram283_checked

def box27031_8_gram275 : Tree 12 := .split 0 0x0 0 10 (-42269787852095) box27031_8_gram276 box27031_8_gram281
private theorem box27031_8_gram275_checked : box27031_8_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram263_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram275_run box27031_8_gram275_left_eq box27031_8_gram275_right_eq box27031_8_gram276_checked box27031_8_gram281_checked

def box27031_8_gram263 : Tree 12 := .split 1 0x9072 4 7 (-160892363325204) box27031_8_gram264 box27031_8_gram275
private theorem box27031_8_gram263_checked : box27031_8_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram262_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram263_run box27031_8_gram263_left_eq box27031_8_gram263_right_eq box27031_8_gram264_checked box27031_8_gram275_checked

private def box27031_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram262_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram286_run0 : Option (Grid 12) := box27031_8_gram286_run0Rows.map Grid.ofRows
private theorem box27031_8_gram286_run0_eq : (box27031_8_gram262_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram286_run0 := by decide +kernel

private theorem box27031_8_gram286_run : box27031_8_gram262_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram286_run0 :=
  box27031_8_gram286_run0_eq

private def box27031_8_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram286_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram286_left : Option (Grid 12) := box27031_8_gram286_leftRows.map Grid.ofRows
private theorem box27031_8_gram286_left_eq : splitChild? row27031Orientation.signs box27031_8_gram286_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram286_left := by decide +kernel

private def box27031_8_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram286_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram286_right : Option (Grid 12) := box27031_8_gram286_rightRows.map Grid.ofRows
private theorem box27031_8_gram286_right_eq : splitChild? row27031Orientation.signs box27031_8_gram286_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram286_right := by decide +kernel

private def box27031_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram286_left.bind (run row27031Orientation.signs 32 0x42104297219791439372743192a032a07340713021309374a273a07290727032a97190717431923132a0a34073407140a13021309174a273a07270327431a470a2703270a340719493747032a470327073407140))).map Grid.toRows)
private def box27031_8_gram287_run0 : Option (Grid 12) := box27031_8_gram287_run0Rows.map Grid.ofRows
private theorem box27031_8_gram287_run0_eq : (box27031_8_gram286_left.bind (run row27031Orientation.signs 32 0x42104297219791439372743192a032a07340713021309374a273a07290727032a97190717431923132a0a34073407140a13021309174a273a07270327431a470a2703270a340719493747032a470327073407140)) = box27031_8_gram287_run0 := by decide +kernel

private def box27031_8_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram287_run0.bind (run row27031Orientation.signs 10 0x42104297219791439372743192a032a073407130))).map Grid.toRows)
private def box27031_8_gram287_run32 : Option (Grid 12) := box27031_8_gram287_run32Rows.map Grid.ofRows
private theorem box27031_8_gram287_run32_eq : (box27031_8_gram287_run0.bind (run row27031Orientation.signs 10 0x42104297219791439372743192a032a073407130)) = box27031_8_gram287_run32 := by decide +kernel

private theorem box27031_8_gram287_run : box27031_8_gram286_left.bind (run row27031Orientation.signs 42 0x42104297219791439372743192a032a07340713021309374a273a07290727032a97190717431923132a0a34073407140a13021309174a273a07270327431a470a2703270a340719493747032a470327073407140) = box27031_8_gram287_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x42104297219791439372743192a032a07340713021309374a273a07290727032a97190717431923132a0a34073407140a13021309174a273a07270327431a470a2703270a340719493747032a470327073407140 box27031_8_gram287_run0_eq (box27031_8_gram287_run32_eq)

def box27031_8_gram287 : Tree 12 := .close 42 0x42104297219791439372743192a032a07340713021309374a273a07290727032a97190717431923132a0a34073407140a13021309174a273a07270327431a470a2703270a340719493747032a470327073407140
private theorem box27031_8_gram287_checked : box27031_8_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram286_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram287_run (by decide +kernel)

private theorem box27031_8_gram288_run : box27031_8_gram286_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram286_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram286_right

private def box27031_8_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram286_right 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram288_left : Option (Grid 12) := box27031_8_gram288_leftRows.map Grid.ofRows
private theorem box27031_8_gram288_left_eq : splitChild? row27031Orientation.signs box27031_8_gram286_right 0 0 0 7 (184002584813056) false = box27031_8_gram288_left := by decide +kernel

private def box27031_8_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram286_right 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram288_right : Option (Grid 12) := box27031_8_gram288_rightRows.map Grid.ofRows
private theorem box27031_8_gram288_right_eq : splitChild? row27031Orientation.signs box27031_8_gram286_right 0 0 0 7 (184002584813056) true = box27031_8_gram288_right := by decide +kernel

private def box27031_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram288_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340))).map Grid.toRows)
private def box27031_8_gram289_run0 : Option (Grid 12) := box27031_8_gram289_run0Rows.map Grid.ofRows
private theorem box27031_8_gram289_run0_eq : (box27031_8_gram288_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340)) = box27031_8_gram289_run0 := by decide +kernel

private theorem box27031_8_gram289_run : box27031_8_gram288_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340) = box27031_8_gram289_run0 :=
  box27031_8_gram289_run0_eq

private def box27031_8_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram289_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram289_left : Option (Grid 12) := box27031_8_gram289_leftRows.map Grid.ofRows
private theorem box27031_8_gram289_left_eq : splitChild? row27031Orientation.signs box27031_8_gram289_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram289_left := by decide +kernel

private def box27031_8_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram289_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram289_right : Option (Grid 12) := box27031_8_gram289_rightRows.map Grid.ofRows
private theorem box27031_8_gram289_right_eq : splitChild? row27031Orientation.signs box27031_8_gram289_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram289_right := by decide +kernel

private def box27031_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram289_left.bind (run row27031Orientation.signs 21 0x21404297219792a4a974a2739231a3403240a42042979174213092a77194a9749374a470327073407140))).map Grid.toRows)
private def box27031_8_gram290_run0 : Option (Grid 12) := box27031_8_gram290_run0Rows.map Grid.ofRows
private theorem box27031_8_gram290_run0_eq : (box27031_8_gram289_left.bind (run row27031Orientation.signs 21 0x21404297219792a4a974a2739231a3403240a42042979174213092a77194a9749374a470327073407140)) = box27031_8_gram290_run0 := by decide +kernel

private theorem box27031_8_gram290_run : box27031_8_gram289_left.bind (run row27031Orientation.signs 21 0x21404297219792a4a974a2739231a3403240a42042979174213092a77194a9749374a470327073407140) = box27031_8_gram290_run0 :=
  box27031_8_gram290_run0_eq

def box27031_8_gram290 : Tree 12 := .close 21 0x21404297219792a4a974a2739231a3403240a42042979174213092a77194a9749374a470327073407140
private theorem box27031_8_gram290_checked : box27031_8_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram289_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram290_run (by decide +kernel)

private def box27031_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram289_right.bind (run row27031Orientation.signs 14 0x72949274923132404297934192312130937491744270327073407140))).map Grid.toRows)
private def box27031_8_gram291_run0 : Option (Grid 12) := box27031_8_gram291_run0Rows.map Grid.ofRows
private theorem box27031_8_gram291_run0_eq : (box27031_8_gram289_right.bind (run row27031Orientation.signs 14 0x72949274923132404297934192312130937491744270327073407140)) = box27031_8_gram291_run0 := by decide +kernel

private theorem box27031_8_gram291_run : box27031_8_gram289_right.bind (run row27031Orientation.signs 14 0x72949274923132404297934192312130937491744270327073407140) = box27031_8_gram291_run0 :=
  box27031_8_gram291_run0_eq

def box27031_8_gram291 : Tree 12 := .close 14 0x72949274923132404297934192312130937491744270327073407140
private theorem box27031_8_gram291_checked : box27031_8_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram289_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram291_run (by decide +kernel)

def box27031_8_gram289 : Tree 12 := .split 8 0x42a0a270a4304230a072a27032707340 4 7 (-137782141837352) box27031_8_gram290 box27031_8_gram291
private theorem box27031_8_gram289_checked : box27031_8_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram288_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram289_run box27031_8_gram289_left_eq box27031_8_gram289_right_eq box27031_8_gram290_checked box27031_8_gram291_checked

private def box27031_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram288_right.bind (run row27031Orientation.signs 32 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270734074307130213070a2a07232a0a270a34073409374917470a2a072a470a27071307320))).map Grid.toRows)
private def box27031_8_gram292_run0 : Option (Grid 12) := box27031_8_gram292_run0Rows.map Grid.ofRows
private theorem box27031_8_gram292_run0_eq : (box27031_8_gram288_right.bind (run row27031Orientation.signs 32 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270734074307130213070a2a07232a0a270a34073409374917470a2a072a470a27071307320)) = box27031_8_gram292_run0 := by decide +kernel

private def box27031_8_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram292_run0.bind (run row27031Orientation.signs 3 0x974292719231))).map Grid.toRows)
private def box27031_8_gram292_run32 : Option (Grid 12) := box27031_8_gram292_run32Rows.map Grid.ofRows
private theorem box27031_8_gram292_run32_eq : (box27031_8_gram292_run0.bind (run row27031Orientation.signs 3 0x974292719231)) = box27031_8_gram292_run32 := by decide +kernel

private theorem box27031_8_gram292_run : box27031_8_gram288_right.bind (run row27031Orientation.signs 35 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270734074307130213070a2a07232a0a270a34073409374917470a2a072a470a27071307320) = box27031_8_gram292_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270734074307130213070a2a07232a0a270a34073409374917470a2a072a470a27071307320 box27031_8_gram292_run0_eq (box27031_8_gram292_run32_eq)

def box27031_8_gram292 : Tree 12 := .close 35 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270734074307130213070a2a07232a0a270a34073409374917470a2a072a470a27071307320
private theorem box27031_8_gram292_checked : box27031_8_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram288_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram292_run (by decide +kernel)

def box27031_8_gram288 : Tree 12 := .split 0 0x0 0 7 (184002584813056) box27031_8_gram289 box27031_8_gram292
private theorem box27031_8_gram288_checked : box27031_8_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram286_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram288_run box27031_8_gram288_left_eq box27031_8_gram288_right_eq box27031_8_gram289_checked box27031_8_gram292_checked

def box27031_8_gram286 : Tree 12 := .split 1 0x7320 4 7 (-160892363325204) box27031_8_gram287 box27031_8_gram288
private theorem box27031_8_gram286_checked : box27031_8_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram262_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram286_run box27031_8_gram286_left_eq box27031_8_gram286_right_eq box27031_8_gram287_checked box27031_8_gram288_checked

def box27031_8_gram262 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box27031_8_gram263 box27031_8_gram286
private theorem box27031_8_gram262_checked : box27031_8_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram214_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram262_run box27031_8_gram262_left_eq box27031_8_gram262_right_eq box27031_8_gram263_checked box27031_8_gram286_checked

def box27031_8_gram214 : Tree 12 := .split 2 0xa4977194 0 10 (-65818790487640) box27031_8_gram215 box27031_8_gram262
theorem box27031_8_gram214_checked : box27031_8_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram213_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram214_run box27031_8_gram214_left_eq box27031_8_gram214_right_eq box27031_8_gram215_checked box27031_8_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
