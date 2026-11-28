module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram211_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_7_gram212_run0 : Option (Grid 12) := box27031_7_gram212_run0Rows.map Grid.ofRows
private theorem box27031_7_gram212_run0_eq : (box27031_7_gram211_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_7_gram212_run0 := by decide +kernel

private theorem box27031_7_gram212_run : box27031_7_gram211_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_7_gram212_run0 :=
  box27031_7_gram212_run0_eq

private def box27031_7_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram212_run0 0 0 0 10 (-65142783726486) false).map Grid.toRows)
private def box27031_7_gram212_left : Option (Grid 12) := box27031_7_gram212_leftRows.map Grid.ofRows
private theorem box27031_7_gram212_left_eq : splitChild? row27031Orientation.signs box27031_7_gram212_run0 0 0 0 10 (-65142783726486) false = box27031_7_gram212_left := by decide +kernel

private def box27031_7_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram212_run0 0 0 0 10 (-65142783726486) true).map Grid.toRows)
private def box27031_7_gram212_right : Option (Grid 12) := box27031_7_gram212_rightRows.map Grid.ofRows
private theorem box27031_7_gram212_right_eq : splitChild? row27031Orientation.signs box27031_7_gram212_run0 0 0 0 10 (-65142783726486) true = box27031_7_gram212_right := by decide +kernel

private def box27031_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram212_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_7_gram213_run0 : Option (Grid 12) := box27031_7_gram213_run0Rows.map Grid.ofRows
private theorem box27031_7_gram213_run0_eq : (box27031_7_gram212_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_7_gram213_run0 := by decide +kernel

private theorem box27031_7_gram213_run : box27031_7_gram212_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_7_gram213_run0 :=
  box27031_7_gram213_run0_eq

private def box27031_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram213_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram213_left : Option (Grid 12) := box27031_7_gram213_leftRows.map Grid.ofRows
private theorem box27031_7_gram213_left_eq : splitChild? row27031Orientation.signs box27031_7_gram213_run0 0 0 0 7 (160344178163677) false = box27031_7_gram213_left := by decide +kernel

private def box27031_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram213_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram213_right : Option (Grid 12) := box27031_7_gram213_rightRows.map Grid.ofRows
private theorem box27031_7_gram213_right_eq : splitChild? row27031Orientation.signs box27031_7_gram213_run0 0 0 0 7 (160344178163677) true = box27031_7_gram213_right := by decide +kernel

private def box27031_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram213_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram214_run0 : Option (Grid 12) := box27031_7_gram214_run0Rows.map Grid.ofRows
private theorem box27031_7_gram214_run0_eq : (box27031_7_gram213_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram214_run0 := by decide +kernel

private theorem box27031_7_gram214_run : box27031_7_gram213_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram214_run0 :=
  box27031_7_gram214_run0_eq

private def box27031_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram214_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram214_left : Option (Grid 12) := box27031_7_gram214_leftRows.map Grid.ofRows
private theorem box27031_7_gram214_left_eq : splitChild? row27031Orientation.signs box27031_7_gram214_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram214_left := by decide +kernel

private def box27031_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram214_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram214_right : Option (Grid 12) := box27031_7_gram214_rightRows.map Grid.ofRows
private theorem box27031_7_gram214_right_eq : splitChild? row27031Orientation.signs box27031_7_gram214_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram214_right := by decide +kernel

private def box27031_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram214_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_7_gram215_run0 : Option (Grid 12) := box27031_7_gram215_run0Rows.map Grid.ofRows
private theorem box27031_7_gram215_run0_eq : (box27031_7_gram214_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_7_gram215_run0 := by decide +kernel

private theorem box27031_7_gram215_run : box27031_7_gram214_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_7_gram215_run0 :=
  box27031_7_gram215_run0_eq

private def box27031_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram215_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram215_left : Option (Grid 12) := box27031_7_gram215_leftRows.map Grid.ofRows
private theorem box27031_7_gram215_left_eq : splitChild? row27031Orientation.signs box27031_7_gram215_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram215_left := by decide +kernel

private def box27031_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram215_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram215_right : Option (Grid 12) := box27031_7_gram215_rightRows.map Grid.ofRows
private theorem box27031_7_gram215_right_eq : splitChild? row27031Orientation.signs box27031_7_gram215_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram215_right := by decide +kernel

private def box27031_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram215_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_7_gram216_run0 : Option (Grid 12) := box27031_7_gram216_run0Rows.map Grid.ofRows
private theorem box27031_7_gram216_run0_eq : (box27031_7_gram215_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_7_gram216_run0 := by decide +kernel

private theorem box27031_7_gram216_run : box27031_7_gram215_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_7_gram216_run0 :=
  box27031_7_gram216_run0_eq

private def box27031_7_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram216_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram216_left : Option (Grid 12) := box27031_7_gram216_leftRows.map Grid.ofRows
private theorem box27031_7_gram216_left_eq : splitChild? row27031Orientation.signs box27031_7_gram216_run0 0 0 0 7 (137144582048527) false = box27031_7_gram216_left := by decide +kernel

private def box27031_7_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram216_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram216_right : Option (Grid 12) := box27031_7_gram216_rightRows.map Grid.ofRows
private theorem box27031_7_gram216_right_eq : splitChild? row27031Orientation.signs box27031_7_gram216_run0 0 0 0 7 (137144582048527) true = box27031_7_gram216_right := by decide +kernel

private def box27031_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram216_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_7_gram217_run0 : Option (Grid 12) := box27031_7_gram217_run0Rows.map Grid.ofRows
private theorem box27031_7_gram217_run0_eq : (box27031_7_gram216_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140)) = box27031_7_gram217_run0 := by decide +kernel

private theorem box27031_7_gram217_run : box27031_7_gram216_left.bind (run row27031Orientation.signs 9 0x42312130429732a0a130a3209174a2707140) = box27031_7_gram217_run0 :=
  box27031_7_gram217_run0_eq

private def box27031_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram217_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram217_left : Option (Grid 12) := box27031_7_gram217_leftRows.map Grid.ofRows
private theorem box27031_7_gram217_left_eq : splitChild? row27031Orientation.signs box27031_7_gram217_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram217_left := by decide +kernel

private def box27031_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram217_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram217_right : Option (Grid 12) := box27031_7_gram217_rightRows.map Grid.ofRows
private theorem box27031_7_gram217_right_eq : splitChild? row27031Orientation.signs box27031_7_gram217_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram217_right := by decide +kernel

private def box27031_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram217_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903191749071934171947340))).map Grid.toRows)
private def box27031_7_gram218_run0 : Option (Grid 12) := box27031_7_gram218_run0Rows.map Grid.ofRows
private theorem box27031_7_gram218_run0_eq : (box27031_7_gram217_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903191749071934171947340)) = box27031_7_gram218_run0 := by decide +kernel

private theorem box27031_7_gram218_run : box27031_7_gram217_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903191749071934171947340) = box27031_7_gram218_run0 :=
  box27031_7_gram218_run0_eq

def box27031_7_gram218 : Tree 12 := .close 12 0x90439372907292a1a9719341903191749071934171947340
private theorem box27031_7_gram218_checked : box27031_7_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram217_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram218_run (by decide +kernel)

private def box27031_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram217_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_7_gram219_run0 : Option (Grid 12) := box27031_7_gram219_run0Rows.map Grid.ofRows
private theorem box27031_7_gram219_run0_eq : (box27031_7_gram217_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_7_gram219_run0 := by decide +kernel

private theorem box27031_7_gram219_run : box27031_7_gram217_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_7_gram219_run0 :=
  box27031_7_gram219_run0_eq

def box27031_7_gram219 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_7_gram219_checked : box27031_7_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram217_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram219_run (by decide +kernel)

def box27031_7_gram217 : Tree 12 := .split 9 0x42312130429732a0a130a3209174a2707140 4 7 (-183543774278827) box27031_7_gram218 box27031_7_gram219
private theorem box27031_7_gram217_checked : box27031_7_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram216_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram217_run box27031_7_gram217_left_eq box27031_7_gram217_right_eq box27031_7_gram218_checked box27031_7_gram219_checked

private def box27031_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram216_right.bind (run row27031Orientation.signs 20 0x2140429792a421434231a4904297907292a1a971907132a0a430a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_7_gram220_run0 : Option (Grid 12) := box27031_7_gram220_run0Rows.map Grid.ofRows
private theorem box27031_7_gram220_run0_eq : (box27031_7_gram216_right.bind (run row27031Orientation.signs 20 0x2140429792a421434231a4904297907292a1a971907132a0a430a1302130a320917432a0a2707140)) = box27031_7_gram220_run0 := by decide +kernel

private theorem box27031_7_gram220_run : box27031_7_gram216_right.bind (run row27031Orientation.signs 20 0x2140429792a421434231a4904297907292a1a971907132a0a430a1302130a320917432a0a2707140) = box27031_7_gram220_run0 :=
  box27031_7_gram220_run0_eq

def box27031_7_gram220 : Tree 12 := .close 20 0x2140429792a421434231a4904297907292a1a971907132a0a430a1302130a320917432a0a2707140
private theorem box27031_7_gram220_checked : box27031_7_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram216_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram220_run (by decide +kernel)

def box27031_7_gram216 : Tree 12 := .split 1 0xa340 0 7 (137144582048527) box27031_7_gram217 box27031_7_gram220
private theorem box27031_7_gram216_checked : box27031_7_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram215_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram216_run box27031_7_gram216_left_eq box27031_7_gram216_right_eq box27031_7_gram217_checked box27031_7_gram220_checked

private def box27031_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram215_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_7_gram221_run0 : Option (Grid 12) := box27031_7_gram221_run0Rows.map Grid.ofRows
private theorem box27031_7_gram221_run0_eq : (box27031_7_gram215_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_7_gram221_run0 := by decide +kernel

private theorem box27031_7_gram221_run : box27031_7_gram215_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_7_gram221_run0 :=
  box27031_7_gram221_run0_eq

private def box27031_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram221_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram221_left : Option (Grid 12) := box27031_7_gram221_leftRows.map Grid.ofRows
private theorem box27031_7_gram221_left_eq : splitChild? row27031Orientation.signs box27031_7_gram221_run0 0 0 0 7 (137144582048527) false = box27031_7_gram221_left := by decide +kernel

private def box27031_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram221_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram221_right : Option (Grid 12) := box27031_7_gram221_rightRows.map Grid.ofRows
private theorem box27031_7_gram221_right_eq : splitChild? row27031Orientation.signs box27031_7_gram221_run0 0 0 0 7 (137144582048527) true = box27031_7_gram221_right := by decide +kernel

private def box27031_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram221_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_7_gram222_run0 : Option (Grid 12) := box27031_7_gram222_run0Rows.map Grid.ofRows
private theorem box27031_7_gram222_run0_eq : (box27031_7_gram221_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_7_gram222_run0 := by decide +kernel

private theorem box27031_7_gram222_run : box27031_7_gram221_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_7_gram222_run0 :=
  box27031_7_gram222_run0_eq

private def box27031_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram222_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram222_left : Option (Grid 12) := box27031_7_gram222_leftRows.map Grid.ofRows
private theorem box27031_7_gram222_left_eq : splitChild? row27031Orientation.signs box27031_7_gram222_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram222_left := by decide +kernel

private def box27031_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram222_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram222_right : Option (Grid 12) := box27031_7_gram222_rightRows.map Grid.ofRows
private theorem box27031_7_gram222_right_eq : splitChild? row27031Orientation.signs box27031_7_gram222_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram222_right := by decide +kernel

private def box27031_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram222_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140))).map Grid.toRows)
private def box27031_7_gram223_run0 : Option (Grid 12) := box27031_7_gram223_run0Rows.map Grid.ofRows
private theorem box27031_7_gram223_run0_eq : (box27031_7_gram222_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140)) = box27031_7_gram223_run0 := by decide +kernel

private theorem box27031_7_gram223_run : box27031_7_gram222_left.bind (run row27031Orientation.signs 15 0x90439372907292a1a97193419031a1309174907193417194917473407140) = box27031_7_gram223_run0 :=
  box27031_7_gram223_run0_eq

def box27031_7_gram223 : Tree 12 := .close 15 0x90439372907292a1a97193419031a1309174907193417194917473407140
private theorem box27031_7_gram223_checked : box27031_7_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram222_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram223_run (by decide +kernel)

private def box27031_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram222_right.bind (run row27031Orientation.signs 11 0x109390439372907292a1a9719341a130917473407140))).map Grid.toRows)
private def box27031_7_gram224_run0 : Option (Grid 12) := box27031_7_gram224_run0Rows.map Grid.ofRows
private theorem box27031_7_gram224_run0_eq : (box27031_7_gram222_right.bind (run row27031Orientation.signs 11 0x109390439372907292a1a9719341a130917473407140)) = box27031_7_gram224_run0 := by decide +kernel

private theorem box27031_7_gram224_run : box27031_7_gram222_right.bind (run row27031Orientation.signs 11 0x109390439372907292a1a9719341a130917473407140) = box27031_7_gram224_run0 :=
  box27031_7_gram224_run0_eq

def box27031_7_gram224 : Tree 12 := .close 11 0x109390439372907292a1a9719341a130917473407140
private theorem box27031_7_gram224_checked : box27031_7_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram222_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram224_run (by decide +kernel)

def box27031_7_gram222 : Tree 12 := .split 3 0x213032a0a270 4 7 (-183543774278827) box27031_7_gram223 box27031_7_gram224
private theorem box27031_7_gram222_checked : box27031_7_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram221_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram222_run box27031_7_gram222_left_eq box27031_7_gram222_right_eq box27031_7_gram223_checked box27031_7_gram224_checked

private def box27031_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram221_right.bind (run row27031Orientation.signs 11 0x92a7a971a430a1302130917432a0a270734071407320))).map Grid.toRows)
private def box27031_7_gram225_run0 : Option (Grid 12) := box27031_7_gram225_run0Rows.map Grid.ofRows
private theorem box27031_7_gram225_run0_eq : (box27031_7_gram221_right.bind (run row27031Orientation.signs 11 0x92a7a971a430a1302130917432a0a270734071407320)) = box27031_7_gram225_run0 := by decide +kernel

private theorem box27031_7_gram225_run : box27031_7_gram221_right.bind (run row27031Orientation.signs 11 0x92a7a971a430a1302130917432a0a270734071407320) = box27031_7_gram225_run0 :=
  box27031_7_gram225_run0_eq

private def box27031_7_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram225_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram225_left : Option (Grid 12) := box27031_7_gram225_leftRows.map Grid.ofRows
private theorem box27031_7_gram225_left_eq : splitChild? row27031Orientation.signs box27031_7_gram225_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram225_left := by decide +kernel

private def box27031_7_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram225_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram225_right : Option (Grid 12) := box27031_7_gram225_rightRows.map Grid.ofRows
private theorem box27031_7_gram225_right_eq : splitChild? row27031Orientation.signs box27031_7_gram225_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram225_right := by decide +kernel

private def box27031_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram225_left.bind (run row27031Orientation.signs 14 0x319493727341923132a0a340a4977194937491742173937273407140))).map Grid.toRows)
private def box27031_7_gram226_run0 : Option (Grid 12) := box27031_7_gram226_run0Rows.map Grid.ofRows
private theorem box27031_7_gram226_run0_eq : (box27031_7_gram225_left.bind (run row27031Orientation.signs 14 0x319493727341923132a0a340a4977194937491742173937273407140)) = box27031_7_gram226_run0 := by decide +kernel

private theorem box27031_7_gram226_run : box27031_7_gram225_left.bind (run row27031Orientation.signs 14 0x319493727341923132a0a340a4977194937491742173937273407140) = box27031_7_gram226_run0 :=
  box27031_7_gram226_run0_eq

def box27031_7_gram226 : Tree 12 := .close 14 0x319493727341923132a0a340a4977194937491742173937273407140
private theorem box27031_7_gram226_checked : box27031_7_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram225_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram226_run (by decide +kernel)

private def box27031_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram225_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934132a0a340a140a420429791747140))).map Grid.toRows)
private def box27031_7_gram227_run0 : Option (Grid 12) := box27031_7_gram227_run0Rows.map Grid.ofRows
private theorem box27031_7_gram227_run0_eq : (box27031_7_gram225_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934132a0a340a140a420429791747140)) = box27031_7_gram227_run0 := by decide +kernel

private theorem box27031_7_gram227_run : box27031_7_gram225_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a9719071934132a0a340a140a420429791747140) = box27031_7_gram227_run0 :=
  box27031_7_gram227_run0_eq

def box27031_7_gram227 : Tree 12 := .close 14 0x90439372907292a1a9719071934132a0a340a140a420429791747140
private theorem box27031_7_gram227_checked : box27031_7_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram225_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram227_run (by decide +kernel)

def box27031_7_gram225 : Tree 12 := .split 11 0x92a7a971a430a1302130917432a0a270734071407320 4 7 (-183543774278827) box27031_7_gram226 box27031_7_gram227
private theorem box27031_7_gram225_checked : box27031_7_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram221_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram225_run box27031_7_gram225_left_eq box27031_7_gram225_right_eq box27031_7_gram226_checked box27031_7_gram227_checked

def box27031_7_gram221 : Tree 12 := .split 1 0xa340 0 7 (137144582048527) box27031_7_gram222 box27031_7_gram225
private theorem box27031_7_gram221_checked : box27031_7_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram215_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram221_run box27031_7_gram221_left_eq box27031_7_gram221_right_eq box27031_7_gram222_checked box27031_7_gram225_checked

def box27031_7_gram215 : Tree 12 := .split 2 0xa4977194 0 10 (-88742881504401) box27031_7_gram216 box27031_7_gram221
private theorem box27031_7_gram215_checked : box27031_7_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram214_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram215_run box27031_7_gram215_left_eq box27031_7_gram215_right_eq box27031_7_gram216_checked box27031_7_gram221_checked

private theorem box27031_7_gram228_run : box27031_7_gram214_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram214_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram214_right

private def box27031_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram214_right 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram228_left : Option (Grid 12) := box27031_7_gram228_leftRows.map Grid.ofRows
private theorem box27031_7_gram228_left_eq : splitChild? row27031Orientation.signs box27031_7_gram214_right 0 0 0 10 (-88742881504401) false = box27031_7_gram228_left := by decide +kernel

private def box27031_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram214_right 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram228_right : Option (Grid 12) := box27031_7_gram228_rightRows.map Grid.ofRows
private theorem box27031_7_gram228_right_eq : splitChild? row27031Orientation.signs box27031_7_gram214_right 0 0 0 10 (-88742881504401) true = box27031_7_gram228_right := by decide +kernel

private theorem box27031_7_gram229_run : box27031_7_gram228_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram228_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram228_left

private def box27031_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram228_left 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram229_left : Option (Grid 12) := box27031_7_gram229_leftRows.map Grid.ofRows
private theorem box27031_7_gram229_left_eq : splitChild? row27031Orientation.signs box27031_7_gram228_left 0 0 0 7 (137144582048527) false = box27031_7_gram229_left := by decide +kernel

private def box27031_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram228_left 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram229_right : Option (Grid 12) := box27031_7_gram229_rightRows.map Grid.ofRows
private theorem box27031_7_gram229_right_eq : splitChild? row27031Orientation.signs box27031_7_gram228_left 0 0 0 7 (137144582048527) true = box27031_7_gram229_right := by decide +kernel

private def box27031_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram229_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270))).map Grid.toRows)
private def box27031_7_gram230_run0 : Option (Grid 12) := box27031_7_gram230_run0Rows.map Grid.ofRows
private theorem box27031_7_gram230_run0_eq : (box27031_7_gram229_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270)) = box27031_7_gram230_run0 := by decide +kernel

private theorem box27031_7_gram230_run : box27031_7_gram229_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270) = box27031_7_gram230_run0 :=
  box27031_7_gram230_run0_eq

private def box27031_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram230_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram230_left : Option (Grid 12) := box27031_7_gram230_leftRows.map Grid.ofRows
private theorem box27031_7_gram230_left_eq : splitChild? row27031Orientation.signs box27031_7_gram230_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram230_left := by decide +kernel

private def box27031_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram230_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram230_right : Option (Grid 12) := box27031_7_gram230_rightRows.map Grid.ofRows
private theorem box27031_7_gram230_right_eq : splitChild? row27031Orientation.signs box27031_7_gram230_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram230_right := by decide +kernel

private def box27031_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram230_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a4707140a430a13071302130a497a37032707340))).map Grid.toRows)
private def box27031_7_gram231_run0 : Option (Grid 12) := box27031_7_gram231_run0Rows.map Grid.ofRows
private theorem box27031_7_gram231_run0_eq : (box27031_7_gram230_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a4707140a430a13071302130a497a37032707340)) = box27031_7_gram231_run0 := by decide +kernel

private theorem box27031_7_gram231_run : box27031_7_gram230_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a4707140a430a13071302130a497a37032707340) = box27031_7_gram231_run0 :=
  box27031_7_gram231_run0_eq

def box27031_7_gram231 : Tree 12 := .close 16 0xa094a9749074907292a1a971a4707140a430a13071302130a497a37032707340
private theorem box27031_7_gram231_checked : box27031_7_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram230_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram231_run (by decide +kernel)

private def box27031_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram230_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_7_gram232_run0 : Option (Grid 12) := box27031_7_gram232_run0Rows.map Grid.ofRows
private theorem box27031_7_gram232_run0_eq : (box27031_7_gram230_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_7_gram232_run0 := by decide +kernel

private theorem box27031_7_gram232_run : box27031_7_gram230_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_7_gram232_run0 :=
  box27031_7_gram232_run0_eq

def box27031_7_gram232 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_7_gram232_checked : box27031_7_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram230_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram232_run (by decide +kernel)

def box27031_7_gram230 : Tree 12 := .split 5 0x9174a4307130a320a270 4 7 (-137144582048528) box27031_7_gram231 box27031_7_gram232
private theorem box27031_7_gram230_checked : box27031_7_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram229_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram230_run box27031_7_gram230_left_eq box27031_7_gram230_right_eq box27031_7_gram231_checked box27031_7_gram232_checked

private def box27031_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram229_right.bind (run row27031Orientation.signs 19 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_7_gram233_run0 : Option (Grid 12) := box27031_7_gram233_run0Rows.map Grid.ofRows
private theorem box27031_7_gram233_run0_eq : (box27031_7_gram229_right.bind (run row27031Orientation.signs 19 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_7_gram233_run0 := by decide +kernel

private theorem box27031_7_gram233_run : box27031_7_gram229_right.bind (run row27031Orientation.signs 19 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_7_gram233_run0 :=
  box27031_7_gram233_run0_eq

def box27031_7_gram233 : Tree 12 := .close 19 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_7_gram233_checked : box27031_7_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram229_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram233_run (by decide +kernel)

def box27031_7_gram229 : Tree 12 := .split 0 0x0 0 7 (137144582048527) box27031_7_gram230 box27031_7_gram233
private theorem box27031_7_gram229_checked : box27031_7_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram228_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram229_run box27031_7_gram229_left_eq box27031_7_gram229_right_eq box27031_7_gram230_checked box27031_7_gram233_checked

private def box27031_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram228_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram234_run0 : Option (Grid 12) := box27031_7_gram234_run0Rows.map Grid.ofRows
private theorem box27031_7_gram234_run0_eq : (box27031_7_gram228_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram234_run0 := by decide +kernel

private theorem box27031_7_gram234_run : box27031_7_gram228_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram234_run0 :=
  box27031_7_gram234_run0_eq

private def box27031_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram234_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram234_left : Option (Grid 12) := box27031_7_gram234_leftRows.map Grid.ofRows
private theorem box27031_7_gram234_left_eq : splitChild? row27031Orientation.signs box27031_7_gram234_run0 0 0 0 7 (137144582048527) false = box27031_7_gram234_left := by decide +kernel

private def box27031_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram234_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram234_right : Option (Grid 12) := box27031_7_gram234_rightRows.map Grid.ofRows
private theorem box27031_7_gram234_right_eq : splitChild? row27031Orientation.signs box27031_7_gram234_run0 0 0 0 7 (137144582048527) true = box27031_7_gram234_right := by decide +kernel

private def box27031_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram234_left.bind (run row27031Orientation.signs 3 0x91747130a270))).map Grid.toRows)
private def box27031_7_gram235_run0 : Option (Grid 12) := box27031_7_gram235_run0Rows.map Grid.ofRows
private theorem box27031_7_gram235_run0_eq : (box27031_7_gram234_left.bind (run row27031Orientation.signs 3 0x91747130a270)) = box27031_7_gram235_run0 := by decide +kernel

private theorem box27031_7_gram235_run : box27031_7_gram234_left.bind (run row27031Orientation.signs 3 0x91747130a270) = box27031_7_gram235_run0 :=
  box27031_7_gram235_run0_eq

private def box27031_7_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram235_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram235_left : Option (Grid 12) := box27031_7_gram235_leftRows.map Grid.ofRows
private theorem box27031_7_gram235_left_eq : splitChild? row27031Orientation.signs box27031_7_gram235_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram235_left := by decide +kernel

private def box27031_7_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram235_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram235_right : Option (Grid 12) := box27031_7_gram235_rightRows.map Grid.ofRows
private theorem box27031_7_gram235_right_eq : splitChild? row27031Orientation.signs box27031_7_gram235_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram235_right := by decide +kernel

private def box27031_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram235_left.bind (run row27031Orientation.signs 15 0x209492749074907292a1a971a14071402140a4977194917442a0a4707140))).map Grid.toRows)
private def box27031_7_gram236_run0 : Option (Grid 12) := box27031_7_gram236_run0Rows.map Grid.ofRows
private theorem box27031_7_gram236_run0_eq : (box27031_7_gram235_left.bind (run row27031Orientation.signs 15 0x209492749074907292a1a971a14071402140a4977194917442a0a4707140)) = box27031_7_gram236_run0 := by decide +kernel

private theorem box27031_7_gram236_run : box27031_7_gram235_left.bind (run row27031Orientation.signs 15 0x209492749074907292a1a971a14071402140a4977194917442a0a4707140) = box27031_7_gram236_run0 :=
  box27031_7_gram236_run0_eq

def box27031_7_gram236 : Tree 12 := .close 15 0x209492749074907292a1a971a14071402140a4977194917442a0a4707140
private theorem box27031_7_gram236_checked : box27031_7_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram235_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram236_run (by decide +kernel)

private def box27031_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram235_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_7_gram237_run0 : Option (Grid 12) := box27031_7_gram237_run0Rows.map Grid.ofRows
private theorem box27031_7_gram237_run0_eq : (box27031_7_gram235_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_7_gram237_run0 := by decide +kernel

private theorem box27031_7_gram237_run : box27031_7_gram235_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_7_gram237_run0 :=
  box27031_7_gram237_run0_eq

def box27031_7_gram237 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_7_gram237_checked : box27031_7_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram235_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram237_run (by decide +kernel)

def box27031_7_gram235 : Tree 12 := .split 3 0x91747130a270 4 7 (-137144582048528) box27031_7_gram236 box27031_7_gram237
private theorem box27031_7_gram235_checked : box27031_7_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram234_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram235_run box27031_7_gram235_left_eq box27031_7_gram235_right_eq box27031_7_gram236_checked box27031_7_gram237_checked

private def box27031_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram234_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320))).map Grid.toRows)
private def box27031_7_gram238_run0 : Option (Grid 12) := box27031_7_gram238_run0Rows.map Grid.ofRows
private theorem box27031_7_gram238_run0_eq : (box27031_7_gram234_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320)) = box27031_7_gram238_run0 := by decide +kernel

private theorem box27031_7_gram238_run : box27031_7_gram234_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320) = box27031_7_gram238_run0 :=
  box27031_7_gram238_run0_eq

def box27031_7_gram238 : Tree 12 := .close 14 0x429792a1a971a1402140917442a0a470a4307130a370a27073407320
private theorem box27031_7_gram238_checked : box27031_7_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram234_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram238_run (by decide +kernel)

def box27031_7_gram234 : Tree 12 := .split 1 0xa430 0 7 (137144582048527) box27031_7_gram235 box27031_7_gram238
private theorem box27031_7_gram234_checked : box27031_7_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram228_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram234_run box27031_7_gram234_left_eq box27031_7_gram234_right_eq box27031_7_gram235_checked box27031_7_gram238_checked

def box27031_7_gram228 : Tree 12 := .split 0 0x0 0 10 (-88742881504401) box27031_7_gram229 box27031_7_gram234
private theorem box27031_7_gram228_checked : box27031_7_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram214_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram228_run box27031_7_gram228_left_eq box27031_7_gram228_right_eq box27031_7_gram229_checked box27031_7_gram234_checked

def box27031_7_gram214 : Tree 12 := .split 1 0x7340 4 7 (-160344178163677) box27031_7_gram215 box27031_7_gram228
private theorem box27031_7_gram214_checked : box27031_7_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram213_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram214_run box27031_7_gram214_left_eq box27031_7_gram214_right_eq box27031_7_gram215_checked box27031_7_gram228_checked

private def box27031_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram213_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram239_run0 : Option (Grid 12) := box27031_7_gram239_run0Rows.map Grid.ofRows
private theorem box27031_7_gram239_run0_eq : (box27031_7_gram213_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram239_run0 := by decide +kernel

private theorem box27031_7_gram239_run : box27031_7_gram213_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram239_run0 :=
  box27031_7_gram239_run0_eq

private def box27031_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram239_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram239_left : Option (Grid 12) := box27031_7_gram239_leftRows.map Grid.ofRows
private theorem box27031_7_gram239_left_eq : splitChild? row27031Orientation.signs box27031_7_gram239_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram239_left := by decide +kernel

private def box27031_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram239_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram239_right : Option (Grid 12) := box27031_7_gram239_rightRows.map Grid.ofRows
private theorem box27031_7_gram239_right_eq : splitChild? row27031Orientation.signs box27031_7_gram239_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram239_right := by decide +kernel

private def box27031_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram239_left.bind (run row27031Orientation.signs 32 0x2140213042103210429721979174423192a0713092a7429790727032a971907174319231a2703270734071302130937491747032743132a0a27073407130703232a0a270a3407340a4977194))).map Grid.toRows)
private def box27031_7_gram240_run0 : Option (Grid 12) := box27031_7_gram240_run0Rows.map Grid.ofRows
private theorem box27031_7_gram240_run0_eq : (box27031_7_gram239_left.bind (run row27031Orientation.signs 32 0x2140213042103210429721979174423192a0713092a7429790727032a971907174319231a2703270734071302130937491747032743132a0a27073407130703232a0a270a3407340a4977194)) = box27031_7_gram240_run0 := by decide +kernel

private def box27031_7_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram240_run0.bind (run row27031Orientation.signs 6 0x214021304210321042972197))).map Grid.toRows)
private def box27031_7_gram240_run32 : Option (Grid 12) := box27031_7_gram240_run32Rows.map Grid.ofRows
private theorem box27031_7_gram240_run32_eq : (box27031_7_gram240_run0.bind (run row27031Orientation.signs 6 0x214021304210321042972197)) = box27031_7_gram240_run32 := by decide +kernel

private theorem box27031_7_gram240_run : box27031_7_gram239_left.bind (run row27031Orientation.signs 38 0x2140213042103210429721979174423192a0713092a7429790727032a971907174319231a2703270734071302130937491747032743132a0a27073407130703232a0a270a3407340a4977194) = box27031_7_gram240_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x2140213042103210429721979174423192a0713092a7429790727032a971907174319231a2703270734071302130937491747032743132a0a27073407130703232a0a270a3407340a4977194 box27031_7_gram240_run0_eq (box27031_7_gram240_run32_eq)

def box27031_7_gram240 : Tree 12 := .close 38 0x2140213042103210429721979174423192a0713092a7429790727032a971907174319231a2703270734071302130937491747032743132a0a27073407130703232a0a270a3407340a4977194
private theorem box27031_7_gram240_checked : box27031_7_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram240_run (by decide +kernel)

private theorem box27031_7_gram241_run : box27031_7_gram239_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram239_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram239_right

private def box27031_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram239_right 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram241_left : Option (Grid 12) := box27031_7_gram241_leftRows.map Grid.ofRows
private theorem box27031_7_gram241_left_eq : splitChild? row27031Orientation.signs box27031_7_gram239_right 0 0 0 10 (-88742881504401) false = box27031_7_gram241_left := by decide +kernel

private def box27031_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram239_right 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram241_right : Option (Grid 12) := box27031_7_gram241_rightRows.map Grid.ofRows
private theorem box27031_7_gram241_right_eq : splitChild? row27031Orientation.signs box27031_7_gram239_right 0 0 0 10 (-88742881504401) true = box27031_7_gram241_right := by decide +kernel

private def box27031_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram241_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_7_gram242_run0 : Option (Grid 12) := box27031_7_gram242_run0Rows.map Grid.ofRows
private theorem box27031_7_gram242_run0_eq : (box27031_7_gram241_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_7_gram242_run0 := by decide +kernel

private theorem box27031_7_gram242_run : box27031_7_gram241_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_7_gram242_run0 :=
  box27031_7_gram242_run0_eq

private def box27031_7_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram242_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram242_left : Option (Grid 12) := box27031_7_gram242_leftRows.map Grid.ofRows
private theorem box27031_7_gram242_left_eq : splitChild? row27031Orientation.signs box27031_7_gram242_run0 0 0 0 7 (183543774278826) false = box27031_7_gram242_left := by decide +kernel

private def box27031_7_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram242_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram242_right : Option (Grid 12) := box27031_7_gram242_rightRows.map Grid.ofRows
private theorem box27031_7_gram242_right_eq : splitChild? row27031Orientation.signs box27031_7_gram242_run0 0 0 0 7 (183543774278826) true = box27031_7_gram242_right := by decide +kernel

private def box27031_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram242_left.bind (run row27031Orientation.signs 9 0x2130a430a130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_7_gram243_run0 : Option (Grid 12) := box27031_7_gram243_run0Rows.map Grid.ofRows
private theorem box27031_7_gram243_run0_eq : (box27031_7_gram242_left.bind (run row27031Orientation.signs 9 0x2130a430a130a320917432a0a370a2707140)) = box27031_7_gram243_run0 := by decide +kernel

private theorem box27031_7_gram243_run : box27031_7_gram242_left.bind (run row27031Orientation.signs 9 0x2130a430a130a320917432a0a370a2707140) = box27031_7_gram243_run0 :=
  box27031_7_gram243_run0_eq

private def box27031_7_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram243_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram243_left : Option (Grid 12) := box27031_7_gram243_leftRows.map Grid.ofRows
private theorem box27031_7_gram243_left_eq : splitChild? row27031Orientation.signs box27031_7_gram243_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram243_left := by decide +kernel

private def box27031_7_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram243_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram243_right : Option (Grid 12) := box27031_7_gram243_rightRows.map Grid.ofRows
private theorem box27031_7_gram243_right_eq : splitChild? row27031Orientation.signs box27031_7_gram243_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram243_right := by decide +kernel

private def box27031_7_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram243_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140))).map Grid.toRows)
private def box27031_7_gram244_run0 : Option (Grid 12) := box27031_7_gram244_run0Rows.map Grid.ofRows
private theorem box27031_7_gram244_run0_eq : (box27031_7_gram243_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140)) = box27031_7_gram244_run0 := by decide +kernel

private theorem box27031_7_gram244_run : box27031_7_gram243_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140) = box27031_7_gram244_run0 :=
  box27031_7_gram244_run0_eq

def box27031_7_gram244 : Tree 12 := .close 13 0x432121402130429792a1a97142a032a0a340a497719491747140
private theorem box27031_7_gram244_checked : box27031_7_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram243_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram244_run (by decide +kernel)

private def box27031_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram243_right.bind (run row27031Orientation.signs 14 0xa974a492a94292a1a97142a0a470a4204297917492a1a971a4717140))).map Grid.toRows)
private def box27031_7_gram245_run0 : Option (Grid 12) := box27031_7_gram245_run0Rows.map Grid.ofRows
private theorem box27031_7_gram245_run0_eq : (box27031_7_gram243_right.bind (run row27031Orientation.signs 14 0xa974a492a94292a1a97142a0a470a4204297917492a1a971a4717140)) = box27031_7_gram245_run0 := by decide +kernel

private theorem box27031_7_gram245_run : box27031_7_gram243_right.bind (run row27031Orientation.signs 14 0xa974a492a94292a1a97142a0a470a4204297917492a1a971a4717140) = box27031_7_gram245_run0 :=
  box27031_7_gram245_run0_eq

def box27031_7_gram245 : Tree 12 := .close 14 0xa974a492a94292a1a97142a0a470a4204297917492a1a971a4717140
private theorem box27031_7_gram245_checked : box27031_7_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram243_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram245_run (by decide +kernel)

def box27031_7_gram243 : Tree 12 := .split 9 0x2130a430a130a320917432a0a370a2707140 4 7 (-137144582048528) box27031_7_gram244 box27031_7_gram245
private theorem box27031_7_gram243_checked : box27031_7_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram242_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram243_run box27031_7_gram243_left_eq box27031_7_gram243_right_eq box27031_7_gram244_checked box27031_7_gram245_checked

private def box27031_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram242_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320))).map Grid.toRows)
private def box27031_7_gram246_run0 : Option (Grid 12) := box27031_7_gram246_run0Rows.map Grid.ofRows
private theorem box27031_7_gram246_run0_eq : (box27031_7_gram242_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320)) = box27031_7_gram246_run0 := by decide +kernel

private theorem box27031_7_gram246_run : box27031_7_gram242_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320) = box27031_7_gram246_run0 :=
  box27031_7_gram246_run0_eq

private def box27031_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram246_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram246_left : Option (Grid 12) := box27031_7_gram246_leftRows.map Grid.ofRows
private theorem box27031_7_gram246_left_eq : splitChild? row27031Orientation.signs box27031_7_gram246_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram246_left := by decide +kernel

private def box27031_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram246_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram246_right : Option (Grid 12) := box27031_7_gram246_rightRows.map Grid.ofRows
private theorem box27031_7_gram246_right_eq : splitChild? row27031Orientation.signs box27031_7_gram246_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram246_right := by decide +kernel

private def box27031_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram246_left.bind (run row27031Orientation.signs 13 0x9043937290727032927192317194937491747143327073407140))).map Grid.toRows)
private def box27031_7_gram247_run0 : Option (Grid 12) := box27031_7_gram247_run0Rows.map Grid.ofRows
private theorem box27031_7_gram247_run0_eq : (box27031_7_gram246_left.bind (run row27031Orientation.signs 13 0x9043937290727032927192317194937491747143327073407140)) = box27031_7_gram247_run0 := by decide +kernel

private theorem box27031_7_gram247_run : box27031_7_gram246_left.bind (run row27031Orientation.signs 13 0x9043937290727032927192317194937491747143327073407140) = box27031_7_gram247_run0 :=
  box27031_7_gram247_run0_eq

def box27031_7_gram247 : Tree 12 := .close 13 0x9043937290727032927192317194937491747143327073407140
private theorem box27031_7_gram247_checked : box27031_7_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram246_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram247_run (by decide +kernel)

private def box27031_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram246_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_7_gram248_run0 : Option (Grid 12) := box27031_7_gram248_run0Rows.map Grid.ofRows
private theorem box27031_7_gram248_run0_eq : (box27031_7_gram246_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_7_gram248_run0 := by decide +kernel

private theorem box27031_7_gram248_run : box27031_7_gram246_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_7_gram248_run0 :=
  box27031_7_gram248_run0_eq

def box27031_7_gram248 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_7_gram248_checked : box27031_7_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram246_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram248_run (by decide +kernel)

def box27031_7_gram246 : Tree 12 := .split 9 0x42a0a430a1302130a320a270327073407320 4 7 (-137144582048528) box27031_7_gram247 box27031_7_gram248
private theorem box27031_7_gram246_checked : box27031_7_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram242_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram246_run box27031_7_gram246_left_eq box27031_7_gram246_right_eq box27031_7_gram247_checked box27031_7_gram248_checked

def box27031_7_gram242 : Tree 12 := .split 1 0xa310 0 7 (183543774278826) box27031_7_gram243 box27031_7_gram246
private theorem box27031_7_gram242_checked : box27031_7_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram241_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram242_run box27031_7_gram242_left_eq box27031_7_gram242_right_eq box27031_7_gram243_checked box27031_7_gram246_checked

private def box27031_7_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram241_right.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_7_gram249_run0 : Option (Grid 12) := box27031_7_gram249_run0Rows.map Grid.ofRows
private theorem box27031_7_gram249_run0_eq : (box27031_7_gram241_right.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_7_gram249_run0 := by decide +kernel

private theorem box27031_7_gram249_run : box27031_7_gram241_right.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_7_gram249_run0 :=
  box27031_7_gram249_run0_eq

private def box27031_7_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram249_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram249_left : Option (Grid 12) := box27031_7_gram249_leftRows.map Grid.ofRows
private theorem box27031_7_gram249_left_eq : splitChild? row27031Orientation.signs box27031_7_gram249_run0 0 0 0 7 (183543774278826) false = box27031_7_gram249_left := by decide +kernel

private def box27031_7_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram249_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram249_right : Option (Grid 12) := box27031_7_gram249_rightRows.map Grid.ofRows
private theorem box27031_7_gram249_right_eq : splitChild? row27031Orientation.signs box27031_7_gram249_run0 0 0 0 7 (183543774278826) true = box27031_7_gram249_right := by decide +kernel

private def box27031_7_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram249_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram250_run0 : Option (Grid 12) := box27031_7_gram250_run0Rows.map Grid.ofRows
private theorem box27031_7_gram250_run0_eq : (box27031_7_gram249_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram250_run0 := by decide +kernel

private theorem box27031_7_gram250_run : box27031_7_gram249_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram250_run0 :=
  box27031_7_gram250_run0_eq

private def box27031_7_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram250_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram250_left : Option (Grid 12) := box27031_7_gram250_leftRows.map Grid.ofRows
private theorem box27031_7_gram250_left_eq : splitChild? row27031Orientation.signs box27031_7_gram250_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram250_left := by decide +kernel

private def box27031_7_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram250_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram250_right : Option (Grid 12) := box27031_7_gram250_rightRows.map Grid.ofRows
private theorem box27031_7_gram250_right_eq : splitChild? row27031Orientation.signs box27031_7_gram250_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram250_right := by decide +kernel

private def box27031_7_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram250_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_7_gram251_run0 : Option (Grid 12) := box27031_7_gram251_run0Rows.map Grid.ofRows
private theorem box27031_7_gram251_run0_eq : (box27031_7_gram250_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140)) = box27031_7_gram251_run0 := by decide +kernel

private theorem box27031_7_gram251_run : box27031_7_gram250_left.bind (run row27031Orientation.signs 13 0x42104297219792a1a97142312130917432a0a3407194a4707140) = box27031_7_gram251_run0 :=
  box27031_7_gram251_run0_eq

def box27031_7_gram251 : Tree 12 := .close 13 0x42104297219792a1a97142312130917432a0a3407194a4707140
private theorem box27031_7_gram251_checked : box27031_7_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram250_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram251_run (by decide +kernel)

private def box27031_7_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram250_right.bind (run row27031Orientation.signs 14 0xa0949074907292a1a971a470a430a13021309174a370327073407140))).map Grid.toRows)
private def box27031_7_gram252_run0 : Option (Grid 12) := box27031_7_gram252_run0Rows.map Grid.ofRows
private theorem box27031_7_gram252_run0_eq : (box27031_7_gram250_right.bind (run row27031Orientation.signs 14 0xa0949074907292a1a971a470a430a13021309174a370327073407140)) = box27031_7_gram252_run0 := by decide +kernel

private theorem box27031_7_gram252_run : box27031_7_gram250_right.bind (run row27031Orientation.signs 14 0xa0949074907292a1a971a470a430a13021309174a370327073407140) = box27031_7_gram252_run0 :=
  box27031_7_gram252_run0_eq

def box27031_7_gram252 : Tree 12 := .close 14 0xa0949074907292a1a971a470a430a13021309174a370327073407140
private theorem box27031_7_gram252_checked : box27031_7_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram250_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram252_run (by decide +kernel)

def box27031_7_gram250 : Tree 12 := .split 1 0xa270 4 7 (-137144582048528) box27031_7_gram251 box27031_7_gram252
private theorem box27031_7_gram250_checked : box27031_7_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram249_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram250_run box27031_7_gram250_left_eq box27031_7_gram250_right_eq box27031_7_gram251_checked box27031_7_gram252_checked

private def box27031_7_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram249_right.bind (run row27031Orientation.signs 11 0x70a242a032a0a270a340a4302130a470327073407320))).map Grid.toRows)
private def box27031_7_gram253_run0 : Option (Grid 12) := box27031_7_gram253_run0Rows.map Grid.ofRows
private theorem box27031_7_gram253_run0_eq : (box27031_7_gram249_right.bind (run row27031Orientation.signs 11 0x70a242a032a0a270a340a4302130a470327073407320)) = box27031_7_gram253_run0 := by decide +kernel

private theorem box27031_7_gram253_run : box27031_7_gram249_right.bind (run row27031Orientation.signs 11 0x70a242a032a0a270a340a4302130a470327073407320) = box27031_7_gram253_run0 :=
  box27031_7_gram253_run0_eq

private def box27031_7_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram253_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram253_left : Option (Grid 12) := box27031_7_gram253_leftRows.map Grid.ofRows
private theorem box27031_7_gram253_left_eq : splitChild? row27031Orientation.signs box27031_7_gram253_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram253_left := by decide +kernel

private def box27031_7_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram253_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram253_right : Option (Grid 12) := box27031_7_gram253_rightRows.map Grid.ofRows
private theorem box27031_7_gram253_right_eq : splitChild? row27031Orientation.signs box27031_7_gram253_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram253_right := by decide +kernel

private def box27031_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram253_left.bind (run row27031Orientation.signs 21 0x7043749292719231423142a032a0a270a340713021303210719493749174217371437032a47073407140))).map Grid.toRows)
private def box27031_7_gram254_run0 : Option (Grid 12) := box27031_7_gram254_run0Rows.map Grid.ofRows
private theorem box27031_7_gram254_run0_eq : (box27031_7_gram253_left.bind (run row27031Orientation.signs 21 0x7043749292719231423142a032a0a270a340713021303210719493749174217371437032a47073407140)) = box27031_7_gram254_run0 := by decide +kernel

private theorem box27031_7_gram254_run : box27031_7_gram253_left.bind (run row27031Orientation.signs 21 0x7043749292719231423142a032a0a270a340713021303210719493749174217371437032a47073407140) = box27031_7_gram254_run0 :=
  box27031_7_gram254_run0_eq

def box27031_7_gram254 : Tree 12 := .close 21 0x7043749292719231423142a032a0a270a340713021303210719493749174217371437032a47073407140
private theorem box27031_7_gram254_checked : box27031_7_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram253_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram254_run (by decide +kernel)

private def box27031_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram253_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140))).map Grid.toRows)
private def box27031_7_gram255_run0 : Option (Grid 12) := box27031_7_gram255_run0Rows.map Grid.ofRows
private theorem box27031_7_gram255_run0_eq : (box27031_7_gram253_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140)) = box27031_7_gram255_run0 := by decide +kernel

private theorem box27031_7_gram255_run : box27031_7_gram253_right.bind (run row27031Orientation.signs 7 0x4210429721979231937491747140) = box27031_7_gram255_run0 :=
  box27031_7_gram255_run0_eq

def box27031_7_gram255 : Tree 12 := .close 7 0x4210429721979231937491747140
private theorem box27031_7_gram255_checked : box27031_7_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram253_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram255_run (by decide +kernel)

def box27031_7_gram253 : Tree 12 := .split 11 0x70a242a032a0a270a340a4302130a470327073407320 4 7 (-137144582048528) box27031_7_gram254 box27031_7_gram255
private theorem box27031_7_gram253_checked : box27031_7_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram249_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram253_run box27031_7_gram253_left_eq box27031_7_gram253_right_eq box27031_7_gram254_checked box27031_7_gram255_checked

def box27031_7_gram249 : Tree 12 := .split 3 0x423032a0a270 0 7 (183543774278826) box27031_7_gram250 box27031_7_gram253
private theorem box27031_7_gram249_checked : box27031_7_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram241_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram249_run box27031_7_gram249_left_eq box27031_7_gram249_right_eq box27031_7_gram250_checked box27031_7_gram253_checked

def box27031_7_gram241 : Tree 12 := .split 0 0x0 0 10 (-88742881504401) box27031_7_gram242 box27031_7_gram249
private theorem box27031_7_gram241_checked : box27031_7_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram239_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram241_run box27031_7_gram241_left_eq box27031_7_gram241_right_eq box27031_7_gram242_checked box27031_7_gram249_checked

def box27031_7_gram239 : Tree 12 := .split 1 0x7320 4 7 (-160344178163677) box27031_7_gram240 box27031_7_gram241
private theorem box27031_7_gram239_checked : box27031_7_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram239_run box27031_7_gram239_left_eq box27031_7_gram239_right_eq box27031_7_gram240_checked box27031_7_gram241_checked

def box27031_7_gram213 : Tree 12 := .split 1 0xa130 0 7 (160344178163677) box27031_7_gram214 box27031_7_gram239
private theorem box27031_7_gram213_checked : box27031_7_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram213_run box27031_7_gram213_left_eq box27031_7_gram213_right_eq box27031_7_gram214_checked box27031_7_gram239_checked

private theorem box27031_7_gram256_run : box27031_7_gram212_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram212_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram212_right

private def box27031_7_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram212_right 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram256_left : Option (Grid 12) := box27031_7_gram256_leftRows.map Grid.ofRows
private theorem box27031_7_gram256_left_eq : splitChild? row27031Orientation.signs box27031_7_gram212_right 0 0 0 7 (160344178163677) false = box27031_7_gram256_left := by decide +kernel

private def box27031_7_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram212_right 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram256_right : Option (Grid 12) := box27031_7_gram256_rightRows.map Grid.ofRows
private theorem box27031_7_gram256_right_eq : splitChild? row27031Orientation.signs box27031_7_gram212_right 0 0 0 7 (160344178163677) true = box27031_7_gram256_right := by decide +kernel

private theorem box27031_7_gram257_run : box27031_7_gram256_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram256_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram256_left

private def box27031_7_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram256_left 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram257_left : Option (Grid 12) := box27031_7_gram257_leftRows.map Grid.ofRows
private theorem box27031_7_gram257_left_eq : splitChild? row27031Orientation.signs box27031_7_gram256_left 0 0 4 7 (-160344178163677) false = box27031_7_gram257_left := by decide +kernel

private def box27031_7_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram256_left 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram257_right : Option (Grid 12) := box27031_7_gram257_rightRows.map Grid.ofRows
private theorem box27031_7_gram257_right_eq : splitChild? row27031Orientation.signs box27031_7_gram256_left 0 0 4 7 (-160344178163677) true = box27031_7_gram257_right := by decide +kernel

private def box27031_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram257_left.bind (run row27031Orientation.signs 3 0xa49742977194))).map Grid.toRows)
private def box27031_7_gram258_run0 : Option (Grid 12) := box27031_7_gram258_run0Rows.map Grid.ofRows
private theorem box27031_7_gram258_run0_eq : (box27031_7_gram257_left.bind (run row27031Orientation.signs 3 0xa49742977194)) = box27031_7_gram258_run0 := by decide +kernel

private theorem box27031_7_gram258_run : box27031_7_gram257_left.bind (run row27031Orientation.signs 3 0xa49742977194) = box27031_7_gram258_run0 :=
  box27031_7_gram258_run0_eq

private def box27031_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram258_run0 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram258_left : Option (Grid 12) := box27031_7_gram258_leftRows.map Grid.ofRows
private theorem box27031_7_gram258_left_eq : splitChild? row27031Orientation.signs box27031_7_gram258_run0 0 0 0 10 (-41542685948571) false = box27031_7_gram258_left := by decide +kernel

private def box27031_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram258_run0 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram258_right : Option (Grid 12) := box27031_7_gram258_rightRows.map Grid.ofRows
private theorem box27031_7_gram258_right_eq : splitChild? row27031Orientation.signs box27031_7_gram258_run0 0 0 0 10 (-41542685948571) true = box27031_7_gram258_right := by decide +kernel

private def box27031_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram258_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_7_gram259_run0 : Option (Grid 12) := box27031_7_gram259_run0Rows.map Grid.ofRows
private theorem box27031_7_gram259_run0_eq : (box27031_7_gram258_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_7_gram259_run0 := by decide +kernel

private theorem box27031_7_gram259_run : box27031_7_gram258_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_7_gram259_run0 :=
  box27031_7_gram259_run0_eq

private def box27031_7_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram259_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram259_left : Option (Grid 12) := box27031_7_gram259_leftRows.map Grid.ofRows
private theorem box27031_7_gram259_left_eq : splitChild? row27031Orientation.signs box27031_7_gram259_run0 0 0 0 7 (137144582048527) false = box27031_7_gram259_left := by decide +kernel

private def box27031_7_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram259_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram259_right : Option (Grid 12) := box27031_7_gram259_rightRows.map Grid.ofRows
private theorem box27031_7_gram259_right_eq : splitChild? row27031Orientation.signs box27031_7_gram259_run0 0 0 0 7 (137144582048527) true = box27031_7_gram259_right := by decide +kernel

private def box27031_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram259_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_7_gram260_run0 : Option (Grid 12) := box27031_7_gram260_run0Rows.map Grid.ofRows
private theorem box27031_7_gram260_run0_eq : (box27031_7_gram259_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_7_gram260_run0 := by decide +kernel

private theorem box27031_7_gram260_run : box27031_7_gram259_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_7_gram260_run0 :=
  box27031_7_gram260_run0_eq

private def box27031_7_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram260_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram260_left : Option (Grid 12) := box27031_7_gram260_leftRows.map Grid.ofRows
private theorem box27031_7_gram260_left_eq : splitChild? row27031Orientation.signs box27031_7_gram260_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram260_left := by decide +kernel

private def box27031_7_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram260_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram260_right : Option (Grid 12) := box27031_7_gram260_rightRows.map Grid.ofRows
private theorem box27031_7_gram260_right_eq : splitChild? row27031Orientation.signs box27031_7_gram260_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram260_right := by decide +kernel

private def box27031_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram260_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a3407194917473407140))).map Grid.toRows)
private def box27031_7_gram261_run0 : Option (Grid 12) := box27031_7_gram261_run0Rows.map Grid.ofRows
private theorem box27031_7_gram261_run0_eq : (box27031_7_gram260_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a3407194917473407140)) = box27031_7_gram261_run0 := by decide +kernel

private theorem box27031_7_gram261_run : box27031_7_gram260_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a49174a971907132a0a3407194917473407140) = box27031_7_gram261_run0 :=
  box27031_7_gram261_run0_eq

def box27031_7_gram261 : Tree 12 := .close 15 0x904393729072934192a090a49174a971907132a0a3407194917473407140
private theorem box27031_7_gram261_checked : box27031_7_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram260_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram261_run (by decide +kernel)

private def box27031_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram260_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram262_run0 : Option (Grid 12) := box27031_7_gram262_run0Rows.map Grid.ofRows
private theorem box27031_7_gram262_run0_eq : (box27031_7_gram260_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_7_gram262_run0 := by decide +kernel

private theorem box27031_7_gram262_run : box27031_7_gram260_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_7_gram262_run0 :=
  box27031_7_gram262_run0_eq

def box27031_7_gram262 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_7_gram262_checked : box27031_7_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram260_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram262_run (by decide +kernel)

def box27031_7_gram260 : Tree 12 := .split 3 0x90a79072a270 4 7 (-183543774278827) box27031_7_gram261 box27031_7_gram262
private theorem box27031_7_gram260_checked : box27031_7_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram259_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram260_run box27031_7_gram260_left_eq box27031_7_gram260_right_eq box27031_7_gram261_checked box27031_7_gram262_checked

private def box27031_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram259_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a340a420429792a090a79072a971a13092a7a971a340917442a0a2707140))).map Grid.toRows)
private def box27031_7_gram263_run0 : Option (Grid 12) := box27031_7_gram263_run0Rows.map Grid.ofRows
private theorem box27031_7_gram263_run0_eq : (box27031_7_gram259_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a340a420429792a090a79072a971a13092a7a971a340917442a0a2707140)) = box27031_7_gram263_run0 := by decide +kernel

private theorem box27031_7_gram263_run : box27031_7_gram259_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a340a420429792a090a79072a971a13092a7a971a340917442a0a2707140) = box27031_7_gram263_run0 :=
  box27031_7_gram263_run0_eq

def box27031_7_gram263 : Tree 12 := .close 21 0x21402130429792a4214332a0a340a420429792a090a79072a971a13092a7a971a340917442a0a2707140
private theorem box27031_7_gram263_checked : box27031_7_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram259_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram263_run (by decide +kernel)

def box27031_7_gram259 : Tree 12 := .split 2 0xa430a130 0 7 (137144582048527) box27031_7_gram260 box27031_7_gram263
private theorem box27031_7_gram259_checked : box27031_7_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram258_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram259_run box27031_7_gram259_left_eq box27031_7_gram259_right_eq box27031_7_gram260_checked box27031_7_gram263_checked

private def box27031_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram258_right.bind (run row27031Orientation.signs 2 0xa340a430))).map Grid.toRows)
private def box27031_7_gram264_run0 : Option (Grid 12) := box27031_7_gram264_run0Rows.map Grid.ofRows
private theorem box27031_7_gram264_run0_eq : (box27031_7_gram258_right.bind (run row27031Orientation.signs 2 0xa340a430)) = box27031_7_gram264_run0 := by decide +kernel

private theorem box27031_7_gram264_run : box27031_7_gram258_right.bind (run row27031Orientation.signs 2 0xa340a430) = box27031_7_gram264_run0 :=
  box27031_7_gram264_run0_eq

private def box27031_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram264_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram264_left : Option (Grid 12) := box27031_7_gram264_leftRows.map Grid.ofRows
private theorem box27031_7_gram264_left_eq : splitChild? row27031Orientation.signs box27031_7_gram264_run0 0 0 0 7 (137144582048527) false = box27031_7_gram264_left := by decide +kernel

private def box27031_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram264_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram264_right : Option (Grid 12) := box27031_7_gram264_rightRows.map Grid.ofRows
private theorem box27031_7_gram264_right_eq : splitChild? row27031Orientation.signs box27031_7_gram264_run0 0 0 0 7 (137144582048527) true = box27031_7_gram264_right := by decide +kernel

private def box27031_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram264_left.bind (run row27031Orientation.signs 3 0x90a732a0a270))).map Grid.toRows)
private def box27031_7_gram265_run0 : Option (Grid 12) := box27031_7_gram265_run0Rows.map Grid.ofRows
private theorem box27031_7_gram265_run0_eq : (box27031_7_gram264_left.bind (run row27031Orientation.signs 3 0x90a732a0a270)) = box27031_7_gram265_run0 := by decide +kernel

private theorem box27031_7_gram265_run : box27031_7_gram264_left.bind (run row27031Orientation.signs 3 0x90a732a0a270) = box27031_7_gram265_run0 :=
  box27031_7_gram265_run0_eq

private def box27031_7_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram265_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram265_left : Option (Grid 12) := box27031_7_gram265_leftRows.map Grid.ofRows
private theorem box27031_7_gram265_left_eq : splitChild? row27031Orientation.signs box27031_7_gram265_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram265_left := by decide +kernel

private def box27031_7_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram265_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram265_right : Option (Grid 12) := box27031_7_gram265_rightRows.map Grid.ofRows
private theorem box27031_7_gram265_right_eq : splitChild? row27031Orientation.signs box27031_7_gram265_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram265_right := by decide +kernel

private def box27031_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram265_left.bind (run row27031Orientation.signs 7 0xa094907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram266_run0 : Option (Grid 12) := box27031_7_gram266_run0Rows.map Grid.ofRows
private theorem box27031_7_gram266_run0_eq : (box27031_7_gram265_left.bind (run row27031Orientation.signs 7 0xa094907292a092a790a4a974a470)) = box27031_7_gram266_run0 := by decide +kernel

private theorem box27031_7_gram266_run : box27031_7_gram265_left.bind (run row27031Orientation.signs 7 0xa094907292a092a790a4a974a470) = box27031_7_gram266_run0 :=
  box27031_7_gram266_run0_eq

def box27031_7_gram266 : Tree 12 := .close 7 0xa094907292a092a790a4a974a470
private theorem box27031_7_gram266_checked : box27031_7_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram265_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram266_run (by decide +kernel)

private def box27031_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram265_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174a47073407140))).map Grid.toRows)
private def box27031_7_gram267_run0 : Option (Grid 12) := box27031_7_gram267_run0Rows.map Grid.ofRows
private theorem box27031_7_gram267_run0_eq : (box27031_7_gram265_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174a47073407140)) = box27031_7_gram267_run0 := by decide +kernel

private theorem box27031_7_gram267_run : box27031_7_gram265_right.bind (run row27031Orientation.signs 12 0x904393729072934192a092a790a4a9749174a47073407140) = box27031_7_gram267_run0 :=
  box27031_7_gram267_run0_eq

def box27031_7_gram267 : Tree 12 := .close 12 0x904393729072934192a092a790a4a9749174a47073407140
private theorem box27031_7_gram267_checked : box27031_7_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram265_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram267_run (by decide +kernel)

def box27031_7_gram265 : Tree 12 := .split 3 0x90a732a0a270 4 7 (-183543774278827) box27031_7_gram266 box27031_7_gram267
private theorem box27031_7_gram265_checked : box27031_7_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram264_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram265_run box27031_7_gram265_left_eq box27031_7_gram265_right_eq box27031_7_gram266_checked box27031_7_gram267_checked

private def box27031_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram264_right.bind (run row27031Orientation.signs 12 0xa420429792a442a0429792a0907292a790a7a974a470a270))).map Grid.toRows)
private def box27031_7_gram268_run0 : Option (Grid 12) := box27031_7_gram268_run0Rows.map Grid.ofRows
private theorem box27031_7_gram268_run0_eq : (box27031_7_gram264_right.bind (run row27031Orientation.signs 12 0xa420429792a442a0429792a0907292a790a7a974a470a270)) = box27031_7_gram268_run0 := by decide +kernel

private theorem box27031_7_gram268_run : box27031_7_gram264_right.bind (run row27031Orientation.signs 12 0xa420429792a442a0429792a0907292a790a7a974a470a270) = box27031_7_gram268_run0 :=
  box27031_7_gram268_run0_eq

def box27031_7_gram268 : Tree 12 := .close 12 0xa420429792a442a0429792a0907292a790a7a974a470a270
private theorem box27031_7_gram268_checked : box27031_7_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram264_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram268_run (by decide +kernel)

def box27031_7_gram264 : Tree 12 := .split 2 0xa340a430 0 7 (137144582048527) box27031_7_gram265 box27031_7_gram268
private theorem box27031_7_gram264_checked : box27031_7_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram258_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram264_run box27031_7_gram264_left_eq box27031_7_gram264_right_eq box27031_7_gram265_checked box27031_7_gram268_checked

def box27031_7_gram258 : Tree 12 := .split 3 0xa49742977194 0 10 (-41542685948571) box27031_7_gram259 box27031_7_gram264
private theorem box27031_7_gram258_checked : box27031_7_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram257_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram258_run box27031_7_gram258_left_eq box27031_7_gram258_right_eq box27031_7_gram259_checked box27031_7_gram264_checked

private theorem box27031_7_gram269_run : box27031_7_gram257_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram257_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram257_right

private def box27031_7_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram257_right 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram269_left : Option (Grid 12) := box27031_7_gram269_leftRows.map Grid.ofRows
private theorem box27031_7_gram269_left_eq : splitChild? row27031Orientation.signs box27031_7_gram257_right 0 0 0 10 (-41542685948571) false = box27031_7_gram269_left := by decide +kernel

private def box27031_7_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram257_right 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram269_right : Option (Grid 12) := box27031_7_gram269_rightRows.map Grid.ofRows
private theorem box27031_7_gram269_right_eq : splitChild? row27031Orientation.signs box27031_7_gram257_right 0 0 0 10 (-41542685948571) true = box27031_7_gram269_right := by decide +kernel

private def box27031_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram269_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram270_run0 : Option (Grid 12) := box27031_7_gram270_run0Rows.map Grid.ofRows
private theorem box27031_7_gram270_run0_eq : (box27031_7_gram269_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram270_run0 := by decide +kernel

private theorem box27031_7_gram270_run : box27031_7_gram269_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram270_run0 :=
  box27031_7_gram270_run0_eq

private def box27031_7_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram270_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram270_left : Option (Grid 12) := box27031_7_gram270_leftRows.map Grid.ofRows
private theorem box27031_7_gram270_left_eq : splitChild? row27031Orientation.signs box27031_7_gram270_run0 0 0 0 7 (137144582048527) false = box27031_7_gram270_left := by decide +kernel

private def box27031_7_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram270_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram270_right : Option (Grid 12) := box27031_7_gram270_rightRows.map Grid.ofRows
private theorem box27031_7_gram270_right_eq : splitChild? row27031Orientation.signs box27031_7_gram270_run0 0 0 0 7 (137144582048527) true = box27031_7_gram270_right := by decide +kernel

private def box27031_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram270_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140))).map Grid.toRows)
private def box27031_7_gram271_run0 : Option (Grid 12) := box27031_7_gram271_run0Rows.map Grid.ofRows
private theorem box27031_7_gram271_run0_eq : (box27031_7_gram270_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140)) = box27031_7_gram271_run0 := by decide +kernel

private theorem box27031_7_gram271_run : box27031_7_gram270_left.bind (run row27031Orientation.signs 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140) = box27031_7_gram271_run0 :=
  box27031_7_gram271_run0_eq

def box27031_7_gram271 : Tree 12 := .close 16 0x429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140
private theorem box27031_7_gram271_checked : box27031_7_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram270_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram271_run (by decide +kernel)

private def box27031_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram270_right.bind (run row27031Orientation.signs 20 0x72407420429792a090a7907292a1a971917442a07140a13071302130a370a2704270327073407320))).map Grid.toRows)
private def box27031_7_gram272_run0 : Option (Grid 12) := box27031_7_gram272_run0Rows.map Grid.ofRows
private theorem box27031_7_gram272_run0_eq : (box27031_7_gram270_right.bind (run row27031Orientation.signs 20 0x72407420429792a090a7907292a1a971917442a07140a13071302130a370a2704270327073407320)) = box27031_7_gram272_run0 := by decide +kernel

private theorem box27031_7_gram272_run : box27031_7_gram270_right.bind (run row27031Orientation.signs 20 0x72407420429792a090a7907292a1a971917442a07140a13071302130a370a2704270327073407320) = box27031_7_gram272_run0 :=
  box27031_7_gram272_run0_eq

def box27031_7_gram272 : Tree 12 := .close 20 0x72407420429792a090a7907292a1a971917442a07140a13071302130a370a2704270327073407320
private theorem box27031_7_gram272_checked : box27031_7_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram270_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram272_run (by decide +kernel)

def box27031_7_gram270 : Tree 12 := .split 1 0xa430 0 7 (137144582048527) box27031_7_gram271 box27031_7_gram272
private theorem box27031_7_gram270_checked : box27031_7_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram269_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram270_run box27031_7_gram270_left_eq box27031_7_gram270_right_eq box27031_7_gram271_checked box27031_7_gram272_checked

private def box27031_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram269_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram273_run0 : Option (Grid 12) := box27031_7_gram273_run0Rows.map Grid.ofRows
private theorem box27031_7_gram273_run0_eq : (box27031_7_gram269_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram273_run0 := by decide +kernel

private theorem box27031_7_gram273_run : box27031_7_gram269_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram273_run0 :=
  box27031_7_gram273_run0_eq

private def box27031_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram273_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram273_left : Option (Grid 12) := box27031_7_gram273_leftRows.map Grid.ofRows
private theorem box27031_7_gram273_left_eq : splitChild? row27031Orientation.signs box27031_7_gram273_run0 0 0 0 7 (137144582048527) false = box27031_7_gram273_left := by decide +kernel

private def box27031_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram273_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram273_right : Option (Grid 12) := box27031_7_gram273_rightRows.map Grid.ofRows
private theorem box27031_7_gram273_right_eq : splitChild? row27031Orientation.signs box27031_7_gram273_run0 0 0 0 7 (137144582048527) true = box27031_7_gram273_right := by decide +kernel

private def box27031_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram273_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340))).map Grid.toRows)
private def box27031_7_gram274_run0 : Option (Grid 12) := box27031_7_gram274_run0Rows.map Grid.ofRows
private theorem box27031_7_gram274_run0_eq : (box27031_7_gram273_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340)) = box27031_7_gram274_run0 := by decide +kernel

private theorem box27031_7_gram274_run : box27031_7_gram273_left.bind (run row27031Orientation.signs 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340) = box27031_7_gram274_run0 :=
  box27031_7_gram274_run0_eq

def box27031_7_gram274 : Tree 12 := .close 14 0x429792a1a97191747140713073a0a340a140214042a0a470a2707340
private theorem box27031_7_gram274_checked : box27031_7_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram273_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram274_run (by decide +kernel)

private def box27031_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram273_right.bind (run row27031Orientation.signs 10 0x9341917471402140713042a0a470a27073407320))).map Grid.toRows)
private def box27031_7_gram275_run0 : Option (Grid 12) := box27031_7_gram275_run0Rows.map Grid.ofRows
private theorem box27031_7_gram275_run0_eq : (box27031_7_gram273_right.bind (run row27031Orientation.signs 10 0x9341917471402140713042a0a470a27073407320)) = box27031_7_gram275_run0 := by decide +kernel

private theorem box27031_7_gram275_run : box27031_7_gram273_right.bind (run row27031Orientation.signs 10 0x9341917471402140713042a0a470a27073407320) = box27031_7_gram275_run0 :=
  box27031_7_gram275_run0_eq

private def box27031_7_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram275_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram275_left : Option (Grid 12) := box27031_7_gram275_leftRows.map Grid.ofRows
private theorem box27031_7_gram275_left_eq : splitChild? row27031Orientation.signs box27031_7_gram275_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram275_left := by decide +kernel

private def box27031_7_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram275_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram275_right : Option (Grid 12) := box27031_7_gram275_rightRows.map Grid.ofRows
private theorem box27031_7_gram275_right_eq : splitChild? row27031Orientation.signs box27031_7_gram275_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram275_right := by decide +kernel

private def box27031_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram275_left.bind (run row27031Orientation.signs 5 0x72404297923132707340))).map Grid.toRows)
private def box27031_7_gram276_run0 : Option (Grid 12) := box27031_7_gram276_run0Rows.map Grid.ofRows
private theorem box27031_7_gram276_run0_eq : (box27031_7_gram275_left.bind (run row27031Orientation.signs 5 0x72404297923132707340)) = box27031_7_gram276_run0 := by decide +kernel

private theorem box27031_7_gram276_run : box27031_7_gram275_left.bind (run row27031Orientation.signs 5 0x72404297923132707340) = box27031_7_gram276_run0 :=
  box27031_7_gram276_run0_eq

def box27031_7_gram276 : Tree 12 := .close 5 0x72404297923132707340
private theorem box27031_7_gram276_checked : box27031_7_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram275_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram276_run (by decide +kernel)

private def box27031_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram275_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_7_gram277_run0 : Option (Grid 12) := box27031_7_gram277_run0Rows.map Grid.ofRows
private theorem box27031_7_gram277_run0_eq : (box27031_7_gram275_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_7_gram277_run0 := by decide +kernel

private theorem box27031_7_gram277_run : box27031_7_gram275_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_7_gram277_run0 :=
  box27031_7_gram277_run0_eq

def box27031_7_gram277 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_7_gram277_checked : box27031_7_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram275_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram277_run (by decide +kernel)

def box27031_7_gram275 : Tree 12 := .split 10 0x9341917471402140713042a0a470a27073407320 4 7 (-137144582048528) box27031_7_gram276 box27031_7_gram277
private theorem box27031_7_gram275_checked : box27031_7_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram273_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram275_run box27031_7_gram275_left_eq box27031_7_gram275_right_eq box27031_7_gram276_checked box27031_7_gram277_checked

def box27031_7_gram273 : Tree 12 := .split 1 0xa430 0 7 (137144582048527) box27031_7_gram274 box27031_7_gram275
private theorem box27031_7_gram273_checked : box27031_7_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram269_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram273_run box27031_7_gram273_left_eq box27031_7_gram273_right_eq box27031_7_gram274_checked box27031_7_gram275_checked

def box27031_7_gram269 : Tree 12 := .split 0 0x0 0 10 (-41542685948571) box27031_7_gram270 box27031_7_gram273
private theorem box27031_7_gram269_checked : box27031_7_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram257_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram269_run box27031_7_gram269_left_eq box27031_7_gram269_right_eq box27031_7_gram270_checked box27031_7_gram273_checked

def box27031_7_gram257 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box27031_7_gram258 box27031_7_gram269
private theorem box27031_7_gram257_checked : box27031_7_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram256_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram257_run box27031_7_gram257_left_eq box27031_7_gram257_right_eq box27031_7_gram258_checked box27031_7_gram269_checked

private def box27031_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram256_right.bind (run row27031Orientation.signs 3 0xa072a2707320))).map Grid.toRows)
private def box27031_7_gram278_run0 : Option (Grid 12) := box27031_7_gram278_run0Rows.map Grid.ofRows
private theorem box27031_7_gram278_run0_eq : (box27031_7_gram256_right.bind (run row27031Orientation.signs 3 0xa072a2707320)) = box27031_7_gram278_run0 := by decide +kernel

private theorem box27031_7_gram278_run : box27031_7_gram256_right.bind (run row27031Orientation.signs 3 0xa072a2707320) = box27031_7_gram278_run0 :=
  box27031_7_gram278_run0_eq

private def box27031_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram278_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram278_left : Option (Grid 12) := box27031_7_gram278_leftRows.map Grid.ofRows
private theorem box27031_7_gram278_left_eq : splitChild? row27031Orientation.signs box27031_7_gram278_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram278_left := by decide +kernel

private def box27031_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram278_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram278_right : Option (Grid 12) := box27031_7_gram278_rightRows.map Grid.ofRows
private theorem box27031_7_gram278_right_eq : splitChild? row27031Orientation.signs box27031_7_gram278_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram278_right := by decide +kernel

private def box27031_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram278_left.bind (run row27031Orientation.signs 32 0x21402130321042972197743192a092a7a27390727032a9719231903142a032a07340a430a1307130213093749174a273a072703290717431a2703270a34073407130429771947032a47032707340))).map Grid.toRows)
private def box27031_7_gram279_run0 : Option (Grid 12) := box27031_7_gram279_run0Rows.map Grid.ofRows
private theorem box27031_7_gram279_run0_eq : (box27031_7_gram278_left.bind (run row27031Orientation.signs 32 0x21402130321042972197743192a092a7a27390727032a9719231903142a032a07340a430a1307130213093749174a273a072703290717431a2703270a34073407130429771947032a47032707340)) = box27031_7_gram279_run0 := by decide +kernel

private def box27031_7_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram279_run0.bind (run row27031Orientation.signs 7 0x21402130321042972197743192a0))).map Grid.toRows)
private def box27031_7_gram279_run32 : Option (Grid 12) := box27031_7_gram279_run32Rows.map Grid.ofRows
private theorem box27031_7_gram279_run32_eq : (box27031_7_gram279_run0.bind (run row27031Orientation.signs 7 0x21402130321042972197743192a0)) = box27031_7_gram279_run32 := by decide +kernel

private theorem box27031_7_gram279_run : box27031_7_gram278_left.bind (run row27031Orientation.signs 39 0x21402130321042972197743192a092a7a27390727032a9719231903142a032a07340a430a1307130213093749174a273a072703290717431a2703270a34073407130429771947032a47032707340) = box27031_7_gram279_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x21402130321042972197743192a092a7a27390727032a9719231903142a032a07340a430a1307130213093749174a273a072703290717431a2703270a34073407130429771947032a47032707340 box27031_7_gram279_run0_eq (box27031_7_gram279_run32_eq)

def box27031_7_gram279 : Tree 12 := .close 39 0x21402130321042972197743192a092a7a27390727032a9719231903142a032a07340a430a1307130213093749174a273a072703290717431a2703270a34073407130429771947032a47032707340
private theorem box27031_7_gram279_checked : box27031_7_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram278_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram279_run (by decide +kernel)

private theorem box27031_7_gram280_run : box27031_7_gram278_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram278_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram278_right

private def box27031_7_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram278_right 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram280_left : Option (Grid 12) := box27031_7_gram280_leftRows.map Grid.ofRows
private theorem box27031_7_gram280_left_eq : splitChild? row27031Orientation.signs box27031_7_gram278_right 0 0 0 7 (183543774278826) false = box27031_7_gram280_left := by decide +kernel

private def box27031_7_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram278_right 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram280_right : Option (Grid 12) := box27031_7_gram280_rightRows.map Grid.ofRows
private theorem box27031_7_gram280_right_eq : splitChild? row27031Orientation.signs box27031_7_gram278_right 0 0 0 7 (183543774278826) true = box27031_7_gram280_right := by decide +kernel

private def box27031_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram280_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_7_gram281_run0 : Option (Grid 12) := box27031_7_gram281_run0Rows.map Grid.ofRows
private theorem box27031_7_gram281_run0_eq : (box27031_7_gram280_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_7_gram281_run0 := by decide +kernel

private theorem box27031_7_gram281_run : box27031_7_gram280_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_7_gram281_run0 :=
  box27031_7_gram281_run0_eq

private def box27031_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram281_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram281_left : Option (Grid 12) := box27031_7_gram281_leftRows.map Grid.ofRows
private theorem box27031_7_gram281_left_eq : splitChild? row27031Orientation.signs box27031_7_gram281_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram281_left := by decide +kernel

private def box27031_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram281_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram281_right : Option (Grid 12) := box27031_7_gram281_rightRows.map Grid.ofRows
private theorem box27031_7_gram281_right_eq : splitChild? row27031Orientation.signs box27031_7_gram281_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram281_right := by decide +kernel

private def box27031_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram281_left.bind (run row27031Orientation.signs 12 0x214042104297219792312130934191747194327073407140))).map Grid.toRows)
private def box27031_7_gram282_run0 : Option (Grid 12) := box27031_7_gram282_run0Rows.map Grid.ofRows
private theorem box27031_7_gram282_run0_eq : (box27031_7_gram281_left.bind (run row27031Orientation.signs 12 0x214042104297219792312130934191747194327073407140)) = box27031_7_gram282_run0 := by decide +kernel

private theorem box27031_7_gram282_run : box27031_7_gram281_left.bind (run row27031Orientation.signs 12 0x214042104297219792312130934191747194327073407140) = box27031_7_gram282_run0 :=
  box27031_7_gram282_run0_eq

def box27031_7_gram282 : Tree 12 := .close 12 0x214042104297219792312130934191747194327073407140
private theorem box27031_7_gram282_checked : box27031_7_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram281_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram282_run (by decide +kernel)

private def box27031_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram281_right.bind (run row27031Orientation.signs 10 0x7240429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_7_gram283_run0 : Option (Grid 12) := box27031_7_gram283_run0Rows.map Grid.ofRows
private theorem box27031_7_gram283_run0_eq : (box27031_7_gram281_right.bind (run row27031Orientation.signs 10 0x7240429792312130937491744270327073407140)) = box27031_7_gram283_run0 := by decide +kernel

private theorem box27031_7_gram283_run : box27031_7_gram281_right.bind (run row27031Orientation.signs 10 0x7240429792312130937491744270327073407140) = box27031_7_gram283_run0 :=
  box27031_7_gram283_run0_eq

def box27031_7_gram283 : Tree 12 := .close 10 0x7240429792312130937491744270327073407140
private theorem box27031_7_gram283_checked : box27031_7_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram281_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram283_run (by decide +kernel)

def box27031_7_gram281 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-137144582048528) box27031_7_gram282 box27031_7_gram283
private theorem box27031_7_gram281_checked : box27031_7_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram280_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram281_run box27031_7_gram281_left_eq box27031_7_gram281_right_eq box27031_7_gram282_checked box27031_7_gram283_checked

private def box27031_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram280_right.bind (run row27031Orientation.signs 32 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270a3407340743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320))).map Grid.toRows)
private def box27031_7_gram284_run0 : Option (Grid 12) := box27031_7_gram284_run0Rows.map Grid.ofRows
private theorem box27031_7_gram284_run0_eq : (box27031_7_gram280_right.bind (run row27031Orientation.signs 32 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270a3407340743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320)) = box27031_7_gram284_run0 := by decide +kernel

private def box27031_7_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram284_run0.bind (run row27031Orientation.signs 5 0x97429271923142a0a430))).map Grid.toRows)
private def box27031_7_gram284_run32 : Option (Grid 12) := box27031_7_gram284_run32Rows.map Grid.ofRows
private theorem box27031_7_gram284_run32_eq : (box27031_7_gram284_run0.bind (run row27031Orientation.signs 5 0x97429271923142a0a430)) = box27031_7_gram284_run32 := by decide +kernel

private theorem box27031_7_gram284_run : box27031_7_gram280_right.bind (run row27031Orientation.signs 37 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270a3407340743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320) = box27031_7_gram284_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270a3407340743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320 box27031_7_gram284_run0_eq (box27031_7_gram284_run32_eq)

def box27031_7_gram284 : Tree 12 := .close 37 0x97429271923142a0a4307430713021304297917470a2a372a072923132a0a370a270a3407340743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320
private theorem box27031_7_gram284_checked : box27031_7_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram280_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram284_run (by decide +kernel)

def box27031_7_gram280 : Tree 12 := .split 0 0x0 0 7 (183543774278826) box27031_7_gram281 box27031_7_gram284
private theorem box27031_7_gram280_checked : box27031_7_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram278_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram280_run box27031_7_gram280_left_eq box27031_7_gram280_right_eq box27031_7_gram281_checked box27031_7_gram284_checked

def box27031_7_gram278 : Tree 12 := .split 3 0xa072a2707320 4 7 (-160344178163677) box27031_7_gram279 box27031_7_gram280
private theorem box27031_7_gram278_checked : box27031_7_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram256_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram278_run box27031_7_gram278_left_eq box27031_7_gram278_right_eq box27031_7_gram279_checked box27031_7_gram280_checked

def box27031_7_gram256 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27031_7_gram257 box27031_7_gram278
private theorem box27031_7_gram256_checked : box27031_7_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram212_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram256_run box27031_7_gram256_left_eq box27031_7_gram256_right_eq box27031_7_gram257_checked box27031_7_gram278_checked

def box27031_7_gram212 : Tree 12 := .split 2 0xa4977194 0 10 (-65142783726486) box27031_7_gram213 box27031_7_gram256
theorem box27031_7_gram212_checked : box27031_7_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram211_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram212_run box27031_7_gram212_left_eq box27031_7_gram212_right_eq box27031_7_gram213_checked box27031_7_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
