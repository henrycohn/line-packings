module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram210_run0 : Option (Grid 12) := box27031_10_gram210_run0Rows.map Grid.ofRows
private theorem box27031_10_gram210_run0_eq : (box27031_10_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram210_run0 := by decide +kernel

private theorem box27031_10_gram210_run : box27031_10_gram209_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram210_run0 :=
  box27031_10_gram210_run0_eq

private def box27031_10_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_run0 0 0 0 10 (-67181168561776) false).map Grid.toRows)
private def box27031_10_gram210_left : Option (Grid 12) := box27031_10_gram210_leftRows.map Grid.ofRows
private theorem box27031_10_gram210_left_eq : splitChild? row27031Orientation.signs box27031_10_gram210_run0 0 0 0 10 (-67181168561776) false = box27031_10_gram210_left := by decide +kernel

private def box27031_10_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_run0 0 0 0 10 (-67181168561776) true).map Grid.toRows)
private def box27031_10_gram210_right : Option (Grid 12) := box27031_10_gram210_rightRows.map Grid.ofRows
private theorem box27031_10_gram210_right_eq : splitChild? row27031Orientation.signs box27031_10_gram210_run0 0 0 0 10 (-67181168561776) true = box27031_10_gram210_right := by decide +kernel

private theorem box27031_10_gram211_run : box27031_10_gram210_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram210_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram210_left

private def box27031_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_left 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram211_left : Option (Grid 12) := box27031_10_gram211_leftRows.map Grid.ofRows
private theorem box27031_10_gram211_left_eq : splitChild? row27031Orientation.signs box27031_10_gram210_left 0 0 0 7 (161990188302143) false = box27031_10_gram211_left := by decide +kernel

private def box27031_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_left 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram211_right : Option (Grid 12) := box27031_10_gram211_rightRows.map Grid.ofRows
private theorem box27031_10_gram211_right_eq : splitChild? row27031Orientation.signs box27031_10_gram210_left 0 0 0 7 (161990188302143) true = box27031_10_gram211_right := by decide +kernel

private theorem box27031_10_gram212_run : box27031_10_gram211_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram211_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram211_left

private def box27031_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram211_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram212_left : Option (Grid 12) := box27031_10_gram212_leftRows.map Grid.ofRows
private theorem box27031_10_gram212_left_eq : splitChild? row27031Orientation.signs box27031_10_gram211_left 0 0 4 7 (-161990188302143) false = box27031_10_gram212_left := by decide +kernel

private def box27031_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram211_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram212_right : Option (Grid 12) := box27031_10_gram212_rightRows.map Grid.ofRows
private theorem box27031_10_gram212_right_eq : splitChild? row27031Orientation.signs box27031_10_gram211_left 0 0 4 7 (-161990188302143) true = box27031_10_gram212_right := by decide +kernel

private def box27031_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram212_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram213_run0 : Option (Grid 12) := box27031_10_gram213_run0Rows.map Grid.ofRows
private theorem box27031_10_gram213_run0_eq : (box27031_10_gram212_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram213_run0 := by decide +kernel

private theorem box27031_10_gram213_run : box27031_10_gram212_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram213_run0 :=
  box27031_10_gram213_run0_eq

private def box27031_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram213_run0 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram213_left : Option (Grid 12) := box27031_10_gram213_leftRows.map Grid.ofRows
private theorem box27031_10_gram213_left_eq : splitChild? row27031Orientation.signs box27031_10_gram213_run0 0 0 0 10 (-90626253487276) false = box27031_10_gram213_left := by decide +kernel

private def box27031_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram213_run0 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram213_right : Option (Grid 12) := box27031_10_gram213_rightRows.map Grid.ofRows
private theorem box27031_10_gram213_right_eq : splitChild? row27031Orientation.signs box27031_10_gram213_run0 0 0 0 10 (-90626253487276) true = box27031_10_gram213_right := by decide +kernel

private def box27031_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram213_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_10_gram214_run0 : Option (Grid 12) := box27031_10_gram214_run0Rows.map Grid.ofRows
private theorem box27031_10_gram214_run0_eq : (box27031_10_gram213_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_10_gram214_run0 := by decide +kernel

private theorem box27031_10_gram214_run : box27031_10_gram213_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_10_gram214_run0 :=
  box27031_10_gram214_run0_eq

private def box27031_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram214_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram214_left : Option (Grid 12) := box27031_10_gram214_leftRows.map Grid.ofRows
private theorem box27031_10_gram214_left_eq : splitChild? row27031Orientation.signs box27031_10_gram214_run0 0 0 0 7 (139059443395827) false = box27031_10_gram214_left := by decide +kernel

private def box27031_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram214_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram214_right : Option (Grid 12) := box27031_10_gram214_rightRows.map Grid.ofRows
private theorem box27031_10_gram214_right_eq : splitChild? row27031Orientation.signs box27031_10_gram214_run0 0 0 0 7 (139059443395827) true = box27031_10_gram214_right := by decide +kernel

private def box27031_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram214_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140))).map Grid.toRows)
private def box27031_10_gram215_run0 : Option (Grid 12) := box27031_10_gram215_run0Rows.map Grid.ofRows
private theorem box27031_10_gram215_run0_eq : (box27031_10_gram214_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140)) = box27031_10_gram215_run0 := by decide +kernel

private theorem box27031_10_gram215_run : box27031_10_gram214_left.bind (run row27031Orientation.signs 9 0x423121304297a130a320917432a0a2707140) = box27031_10_gram215_run0 :=
  box27031_10_gram215_run0_eq

private def box27031_10_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram215_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram215_left : Option (Grid 12) := box27031_10_gram215_leftRows.map Grid.ofRows
private theorem box27031_10_gram215_left_eq : splitChild? row27031Orientation.signs box27031_10_gram215_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram215_left := by decide +kernel

private def box27031_10_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram215_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram215_right : Option (Grid 12) := box27031_10_gram215_rightRows.map Grid.ofRows
private theorem box27031_10_gram215_right_eq : splitChild? row27031Orientation.signs box27031_10_gram215_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram215_right := by decide +kernel

private def box27031_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram215_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340))).map Grid.toRows)
private def box27031_10_gram216_run0 : Option (Grid 12) := box27031_10_gram216_run0Rows.map Grid.ofRows
private theorem box27031_10_gram216_run0_eq : (box27031_10_gram215_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340)) = box27031_10_gram216_run0 := by decide +kernel

private theorem box27031_10_gram216_run : box27031_10_gram215_left.bind (run row27031Orientation.signs 10 0x90439372907292a1a97190719341917471947340) = box27031_10_gram216_run0 :=
  box27031_10_gram216_run0_eq

def box27031_10_gram216 : Tree 12 := .close 10 0x90439372907292a1a97190719341917471947340
private theorem box27031_10_gram216_checked : box27031_10_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram215_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram216_run (by decide +kernel)

private def box27031_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram215_right.bind (run row27031Orientation.signs 15 0x90439372907292a1a9719071934132404297917492a1a971427073407140))).map Grid.toRows)
private def box27031_10_gram217_run0 : Option (Grid 12) := box27031_10_gram217_run0Rows.map Grid.ofRows
private theorem box27031_10_gram217_run0_eq : (box27031_10_gram215_right.bind (run row27031Orientation.signs 15 0x90439372907292a1a9719071934132404297917492a1a971427073407140)) = box27031_10_gram217_run0 := by decide +kernel

private theorem box27031_10_gram217_run : box27031_10_gram215_right.bind (run row27031Orientation.signs 15 0x90439372907292a1a9719071934132404297917492a1a971427073407140) = box27031_10_gram217_run0 :=
  box27031_10_gram217_run0_eq

def box27031_10_gram217 : Tree 12 := .close 15 0x90439372907292a1a9719071934132404297917492a1a971427073407140
private theorem box27031_10_gram217_checked : box27031_10_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram215_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram217_run (by decide +kernel)

def box27031_10_gram215 : Tree 12 := .split 9 0x423121304297a130a320917432a0a2707140 4 7 (-184920933208459) box27031_10_gram216 box27031_10_gram217
private theorem box27031_10_gram215_checked : box27031_10_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram214_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram215_run box27031_10_gram215_left_eq box27031_10_gram215_right_eq box27031_10_gram216_checked box27031_10_gram217_checked

private def box27031_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram214_right.bind (run row27031Orientation.signs 22 0x21402130321021433240429792a44231a4904297907292a1a9719071a430a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_10_gram218_run0 : Option (Grid 12) := box27031_10_gram218_run0Rows.map Grid.ofRows
private theorem box27031_10_gram218_run0_eq : (box27031_10_gram214_right.bind (run row27031Orientation.signs 22 0x21402130321021433240429792a44231a4904297907292a1a9719071a430a1302130a320917432a0a2707140)) = box27031_10_gram218_run0 := by decide +kernel

private theorem box27031_10_gram218_run : box27031_10_gram214_right.bind (run row27031Orientation.signs 22 0x21402130321021433240429792a44231a4904297907292a1a9719071a430a1302130a320917432a0a2707140) = box27031_10_gram218_run0 :=
  box27031_10_gram218_run0_eq

def box27031_10_gram218 : Tree 12 := .close 22 0x21402130321021433240429792a44231a4904297907292a1a9719071a430a1302130a320917432a0a2707140
private theorem box27031_10_gram218_checked : box27031_10_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram218_run (by decide +kernel)

def box27031_10_gram214 : Tree 12 := .split 1 0xa340 0 7 (139059443395827) box27031_10_gram215 box27031_10_gram218
private theorem box27031_10_gram214_checked : box27031_10_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram213_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram214_run box27031_10_gram214_left_eq box27031_10_gram214_right_eq box27031_10_gram215_checked box27031_10_gram218_checked

private def box27031_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram213_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_10_gram219_run0 : Option (Grid 12) := box27031_10_gram219_run0Rows.map Grid.ofRows
private theorem box27031_10_gram219_run0_eq : (box27031_10_gram213_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_10_gram219_run0 := by decide +kernel

private theorem box27031_10_gram219_run : box27031_10_gram213_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_10_gram219_run0 :=
  box27031_10_gram219_run0_eq

private def box27031_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram219_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram219_left : Option (Grid 12) := box27031_10_gram219_leftRows.map Grid.ofRows
private theorem box27031_10_gram219_left_eq : splitChild? row27031Orientation.signs box27031_10_gram219_run0 0 0 0 7 (139059443395827) false = box27031_10_gram219_left := by decide +kernel

private def box27031_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram219_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram219_right : Option (Grid 12) := box27031_10_gram219_rightRows.map Grid.ofRows
private theorem box27031_10_gram219_right_eq : splitChild? row27031Orientation.signs box27031_10_gram219_run0 0 0 0 7 (139059443395827) true = box27031_10_gram219_right := by decide +kernel

private def box27031_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram219_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_10_gram220_run0 : Option (Grid 12) := box27031_10_gram220_run0Rows.map Grid.ofRows
private theorem box27031_10_gram220_run0_eq : (box27031_10_gram219_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_10_gram220_run0 := by decide +kernel

private theorem box27031_10_gram220_run : box27031_10_gram219_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_10_gram220_run0 :=
  box27031_10_gram220_run0_eq

private def box27031_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram220_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram220_left : Option (Grid 12) := box27031_10_gram220_leftRows.map Grid.ofRows
private theorem box27031_10_gram220_left_eq : splitChild? row27031Orientation.signs box27031_10_gram220_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram220_left := by decide +kernel

private def box27031_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram220_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram220_right : Option (Grid 12) := box27031_10_gram220_rightRows.map Grid.ofRows
private theorem box27031_10_gram220_right_eq : splitChild? row27031Orientation.signs box27031_10_gram220_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram220_right := by decide +kernel

private def box27031_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram220_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140))).map Grid.toRows)
private def box27031_10_gram221_run0 : Option (Grid 12) := box27031_10_gram221_run0Rows.map Grid.ofRows
private theorem box27031_10_gram221_run0_eq : (box27031_10_gram220_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140)) = box27031_10_gram221_run0 := by decide +kernel

private theorem box27031_10_gram221_run : box27031_10_gram220_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140) = box27031_10_gram221_run0 :=
  box27031_10_gram221_run0_eq

def box27031_10_gram221 : Tree 12 := .close 11 0x90439372907292a1a971907193419174719473407140
private theorem box27031_10_gram221_checked : box27031_10_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram220_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram221_run (by decide +kernel)

private def box27031_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram220_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a470a4309174a37073407140))).map Grid.toRows)
private def box27031_10_gram222_run0 : Option (Grid 12) := box27031_10_gram222_run0Rows.map Grid.ofRows
private theorem box27031_10_gram222_run0_eq : (box27031_10_gram220_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a470a4309174a37073407140)) = box27031_10_gram222_run0 := by decide +kernel

private theorem box27031_10_gram222_run : box27031_10_gram220_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a470a4309174a37073407140) = box27031_10_gram222_run0 :=
  box27031_10_gram222_run0_eq

def box27031_10_gram222 : Tree 12 := .close 10 0xa094907292a1a971a470a4309174a37073407140
private theorem box27031_10_gram222_checked : box27031_10_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram220_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram222_run (by decide +kernel)

def box27031_10_gram220 : Tree 12 := .split 3 0x213032a0a270 4 7 (-184920933208459) box27031_10_gram221 box27031_10_gram222
private theorem box27031_10_gram220_checked : box27031_10_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram219_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram220_run box27031_10_gram220_left_eq box27031_10_gram220_right_eq box27031_10_gram221_checked box27031_10_gram222_checked

private def box27031_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram219_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_10_gram223_run0 : Option (Grid 12) := box27031_10_gram223_run0Rows.map Grid.ofRows
private theorem box27031_10_gram223_run0_eq : (box27031_10_gram219_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_10_gram223_run0 := by decide +kernel

private theorem box27031_10_gram223_run : box27031_10_gram219_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_10_gram223_run0 :=
  box27031_10_gram223_run0_eq

private def box27031_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram223_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram223_left : Option (Grid 12) := box27031_10_gram223_leftRows.map Grid.ofRows
private theorem box27031_10_gram223_left_eq : splitChild? row27031Orientation.signs box27031_10_gram223_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram223_left := by decide +kernel

private def box27031_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram223_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram223_right : Option (Grid 12) := box27031_10_gram223_rightRows.map Grid.ofRows
private theorem box27031_10_gram223_right_eq : splitChild? row27031Orientation.signs box27031_10_gram223_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram223_right := by decide +kernel

private def box27031_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram223_left.bind (run row27031Orientation.signs 2 0x72107194))).map Grid.toRows)
private def box27031_10_gram224_run0 : Option (Grid 12) := box27031_10_gram224_run0Rows.map Grid.ofRows
private theorem box27031_10_gram224_run0_eq : (box27031_10_gram223_left.bind (run row27031Orientation.signs 2 0x72107194)) = box27031_10_gram224_run0 := by decide +kernel

private theorem box27031_10_gram224_run : box27031_10_gram223_left.bind (run row27031Orientation.signs 2 0x72107194) = box27031_10_gram224_run0 :=
  box27031_10_gram224_run0_eq

def box27031_10_gram224 : Tree 12 := .close 2 0x72107194
private theorem box27031_10_gram224_checked : box27031_10_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram223_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram224_run (by decide +kernel)

private def box27031_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram223_right.bind (run row27031Orientation.signs 9 0x42104297219792a1a9714231429791747140))).map Grid.toRows)
private def box27031_10_gram225_run0 : Option (Grid 12) := box27031_10_gram225_run0Rows.map Grid.ofRows
private theorem box27031_10_gram225_run0_eq : (box27031_10_gram223_right.bind (run row27031Orientation.signs 9 0x42104297219792a1a9714231429791747140)) = box27031_10_gram225_run0 := by decide +kernel

private theorem box27031_10_gram225_run : box27031_10_gram223_right.bind (run row27031Orientation.signs 9 0x42104297219792a1a9714231429791747140) = box27031_10_gram225_run0 :=
  box27031_10_gram225_run0_eq

def box27031_10_gram225 : Tree 12 := .close 9 0x42104297219792a1a9714231429791747140
private theorem box27031_10_gram225_checked : box27031_10_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram223_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram225_run (by decide +kernel)

def box27031_10_gram223 : Tree 12 := .split 3 0x213032a0a270 4 7 (-184920933208459) box27031_10_gram224 box27031_10_gram225
private theorem box27031_10_gram223_checked : box27031_10_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram219_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram223_run box27031_10_gram223_left_eq box27031_10_gram223_right_eq box27031_10_gram224_checked box27031_10_gram225_checked

def box27031_10_gram219 : Tree 12 := .split 2 0xa340a130 0 7 (139059443395827) box27031_10_gram220 box27031_10_gram223
private theorem box27031_10_gram219_checked : box27031_10_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram219_run box27031_10_gram219_left_eq box27031_10_gram219_right_eq box27031_10_gram220_checked box27031_10_gram223_checked

def box27031_10_gram213 : Tree 12 := .split 2 0xa4977194 0 10 (-90626253487276) box27031_10_gram214 box27031_10_gram219
private theorem box27031_10_gram213_checked : box27031_10_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram213_run box27031_10_gram213_left_eq box27031_10_gram213_right_eq box27031_10_gram214_checked box27031_10_gram219_checked

private theorem box27031_10_gram226_run : box27031_10_gram212_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram212_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram212_right

private def box27031_10_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram212_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram226_left : Option (Grid 12) := box27031_10_gram226_leftRows.map Grid.ofRows
private theorem box27031_10_gram226_left_eq : splitChild? row27031Orientation.signs box27031_10_gram212_right 0 0 0 10 (-90626253487276) false = box27031_10_gram226_left := by decide +kernel

private def box27031_10_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram212_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram226_right : Option (Grid 12) := box27031_10_gram226_rightRows.map Grid.ofRows
private theorem box27031_10_gram226_right_eq : splitChild? row27031Orientation.signs box27031_10_gram212_right 0 0 0 10 (-90626253487276) true = box27031_10_gram226_right := by decide +kernel

private def box27031_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram226_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_10_gram227_run0 : Option (Grid 12) := box27031_10_gram227_run0Rows.map Grid.ofRows
private theorem box27031_10_gram227_run0_eq : (box27031_10_gram226_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_10_gram227_run0 := by decide +kernel

private theorem box27031_10_gram227_run : box27031_10_gram226_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_10_gram227_run0 :=
  box27031_10_gram227_run0_eq

private def box27031_10_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram227_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram227_left : Option (Grid 12) := box27031_10_gram227_leftRows.map Grid.ofRows
private theorem box27031_10_gram227_left_eq : splitChild? row27031Orientation.signs box27031_10_gram227_run0 0 0 0 7 (139059443395827) false = box27031_10_gram227_left := by decide +kernel

private def box27031_10_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram227_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram227_right : Option (Grid 12) := box27031_10_gram227_rightRows.map Grid.ofRows
private theorem box27031_10_gram227_right_eq : splitChild? row27031Orientation.signs box27031_10_gram227_run0 0 0 0 7 (139059443395827) true = box27031_10_gram227_right := by decide +kernel

private def box27031_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram227_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270))).map Grid.toRows)
private def box27031_10_gram228_run0 : Option (Grid 12) := box27031_10_gram228_run0Rows.map Grid.ofRows
private theorem box27031_10_gram228_run0_eq : (box27031_10_gram227_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270)) = box27031_10_gram228_run0 := by decide +kernel

private theorem box27031_10_gram228_run : box27031_10_gram227_left.bind (run row27031Orientation.signs 5 0x9174a4307130a320a270) = box27031_10_gram228_run0 :=
  box27031_10_gram228_run0_eq

private def box27031_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram228_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram228_left : Option (Grid 12) := box27031_10_gram228_leftRows.map Grid.ofRows
private theorem box27031_10_gram228_left_eq : splitChild? row27031Orientation.signs box27031_10_gram228_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram228_left := by decide +kernel

private def box27031_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram228_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram228_right : Option (Grid 12) := box27031_10_gram228_rightRows.map Grid.ofRows
private theorem box27031_10_gram228_right_eq : splitChild? row27031Orientation.signs box27031_10_gram228_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram228_right := by decide +kernel

private def box27031_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram228_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a470a430a13071302130a4979174a370327073407140))).map Grid.toRows)
private def box27031_10_gram229_run0 : Option (Grid 12) := box27031_10_gram229_run0Rows.map Grid.ofRows
private theorem box27031_10_gram229_run0_eq : (box27031_10_gram228_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a470a430a13071302130a4979174a370327073407140)) = box27031_10_gram229_run0 := by decide +kernel

private theorem box27031_10_gram229_run : box27031_10_gram228_left.bind (run row27031Orientation.signs 17 0xa094a9749074907292a1a971a470a430a13071302130a4979174a370327073407140) = box27031_10_gram229_run0 :=
  box27031_10_gram229_run0_eq

def box27031_10_gram229 : Tree 12 := .close 17 0xa094a9749074907292a1a971a470a430a13071302130a4979174a370327073407140
private theorem box27031_10_gram229_checked : box27031_10_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram228_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram229_run (by decide +kernel)

private def box27031_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram228_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140))).map Grid.toRows)
private def box27031_10_gram230_run0 : Option (Grid 12) := box27031_10_gram230_run0Rows.map Grid.ofRows
private theorem box27031_10_gram230_run0_eq : (box27031_10_gram228_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140)) = box27031_10_gram230_run0 := by decide +kernel

private theorem box27031_10_gram230_run : box27031_10_gram228_right.bind (run row27031Orientation.signs 9 0x209792a490a4a9749274907142a0a4707140) = box27031_10_gram230_run0 :=
  box27031_10_gram230_run0_eq

def box27031_10_gram230 : Tree 12 := .close 9 0x209792a490a4a9749274907142a0a4707140
private theorem box27031_10_gram230_checked : box27031_10_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram230_run (by decide +kernel)

def box27031_10_gram228 : Tree 12 := .split 5 0x9174a4307130a320a270 4 7 (-139059443395828) box27031_10_gram229 box27031_10_gram230
private theorem box27031_10_gram228_checked : box27031_10_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram228_run box27031_10_gram228_left_eq box27031_10_gram228_right_eq box27031_10_gram229_checked box27031_10_gram230_checked

private def box27031_10_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram227_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320))).map Grid.toRows)
private def box27031_10_gram231_run0 : Option (Grid 12) := box27031_10_gram231_run0Rows.map Grid.ofRows
private theorem box27031_10_gram231_run0_eq : (box27031_10_gram227_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320)) = box27031_10_gram231_run0 := by decide +kernel

private theorem box27031_10_gram231_run : box27031_10_gram227_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320) = box27031_10_gram231_run0 :=
  box27031_10_gram231_run0_eq

private def box27031_10_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram231_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram231_left : Option (Grid 12) := box27031_10_gram231_leftRows.map Grid.ofRows
private theorem box27031_10_gram231_left_eq : splitChild? row27031Orientation.signs box27031_10_gram231_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram231_left := by decide +kernel

private def box27031_10_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram231_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram231_right : Option (Grid 12) := box27031_10_gram231_rightRows.map Grid.ofRows
private theorem box27031_10_gram231_right_eq : splitChild? row27031Orientation.signs box27031_10_gram231_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram231_right := by decide +kernel

private def box27031_10_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram231_left.bind (run row27031Orientation.signs 14 0x429792a4a97492a1a97142a0a4707140a430a49771949174a3707340))).map Grid.toRows)
private def box27031_10_gram232_run0 : Option (Grid 12) := box27031_10_gram232_run0Rows.map Grid.ofRows
private theorem box27031_10_gram232_run0_eq : (box27031_10_gram231_left.bind (run row27031Orientation.signs 14 0x429792a4a97492a1a97142a0a4707140a430a49771949174a3707340)) = box27031_10_gram232_run0 := by decide +kernel

private theorem box27031_10_gram232_run : box27031_10_gram231_left.bind (run row27031Orientation.signs 14 0x429792a4a97492a1a97142a0a4707140a430a49771949174a3707340) = box27031_10_gram232_run0 :=
  box27031_10_gram232_run0_eq

def box27031_10_gram232 : Tree 12 := .close 14 0x429792a4a97492a1a97142a0a4707140a430a49771949174a3707340
private theorem box27031_10_gram232_checked : box27031_10_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram231_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram232_run (by decide +kernel)

private def box27031_10_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram231_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97142a0a4707140))).map Grid.toRows)
private def box27031_10_gram233_run0 : Option (Grid 12) := box27031_10_gram233_run0Rows.map Grid.ofRows
private theorem box27031_10_gram233_run0_eq : (box27031_10_gram231_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97142a0a4707140)) = box27031_10_gram233_run0 := by decide +kernel

private theorem box27031_10_gram233_run : box27031_10_gram231_right.bind (run row27031Orientation.signs 7 0x7420429792a1a97142a0a4707140) = box27031_10_gram233_run0 :=
  box27031_10_gram233_run0_eq

def box27031_10_gram233 : Tree 12 := .close 7 0x7420429792a1a97142a0a4707140
private theorem box27031_10_gram233_checked : box27031_10_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram231_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram233_run (by decide +kernel)

def box27031_10_gram231 : Tree 12 := .split 11 0x2130917432a0a430a1307130a320a270734071407320 4 7 (-139059443395828) box27031_10_gram232 box27031_10_gram233
private theorem box27031_10_gram231_checked : box27031_10_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram231_run box27031_10_gram231_left_eq box27031_10_gram231_right_eq box27031_10_gram232_checked box27031_10_gram233_checked

def box27031_10_gram227 : Tree 12 := .split 1 0xa310 0 7 (139059443395827) box27031_10_gram228 box27031_10_gram231
private theorem box27031_10_gram227_checked : box27031_10_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram227_run box27031_10_gram227_left_eq box27031_10_gram227_right_eq box27031_10_gram228_checked box27031_10_gram231_checked

private def box27031_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram226_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram234_run0 : Option (Grid 12) := box27031_10_gram234_run0Rows.map Grid.ofRows
private theorem box27031_10_gram234_run0_eq : (box27031_10_gram226_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram234_run0 := by decide +kernel

private theorem box27031_10_gram234_run : box27031_10_gram226_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram234_run0 :=
  box27031_10_gram234_run0_eq

private def box27031_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram234_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram234_left : Option (Grid 12) := box27031_10_gram234_leftRows.map Grid.ofRows
private theorem box27031_10_gram234_left_eq : splitChild? row27031Orientation.signs box27031_10_gram234_run0 0 0 0 7 (139059443395827) false = box27031_10_gram234_left := by decide +kernel

private def box27031_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram234_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram234_right : Option (Grid 12) := box27031_10_gram234_rightRows.map Grid.ofRows
private theorem box27031_10_gram234_right_eq : splitChild? row27031Orientation.signs box27031_10_gram234_run0 0 0 0 7 (139059443395827) true = box27031_10_gram234_right := by decide +kernel

private def box27031_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram234_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram235_run0 : Option (Grid 12) := box27031_10_gram235_run0Rows.map Grid.ofRows
private theorem box27031_10_gram235_run0_eq : (box27031_10_gram234_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram235_run0 := by decide +kernel

private theorem box27031_10_gram235_run : box27031_10_gram234_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram235_run0 :=
  box27031_10_gram235_run0_eq

private def box27031_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram235_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram235_left : Option (Grid 12) := box27031_10_gram235_leftRows.map Grid.ofRows
private theorem box27031_10_gram235_left_eq : splitChild? row27031Orientation.signs box27031_10_gram235_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram235_left := by decide +kernel

private def box27031_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram235_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram235_right : Option (Grid 12) := box27031_10_gram235_rightRows.map Grid.ofRows
private theorem box27031_10_gram235_right_eq : splitChild? row27031Orientation.signs box27031_10_gram235_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram235_right := by decide +kernel

private def box27031_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram235_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a1402140a497a974917442a0a4707140))).map Grid.toRows)
private def box27031_10_gram236_run0 : Option (Grid 12) := box27031_10_gram236_run0Rows.map Grid.ofRows
private theorem box27031_10_gram236_run0_eq : (box27031_10_gram235_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a1402140a497a974917442a0a4707140)) = box27031_10_gram236_run0 := by decide +kernel

private theorem box27031_10_gram236_run : box27031_10_gram235_left.bind (run row27031Orientation.signs 13 0xa094a9749074907292a1a1402140a497a974917442a0a4707140) = box27031_10_gram236_run0 :=
  box27031_10_gram236_run0_eq

def box27031_10_gram236 : Tree 12 := .close 13 0xa094a9749074907292a1a1402140a497a974917442a0a4707140
private theorem box27031_10_gram236_checked : box27031_10_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram235_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram236_run (by decide +kernel)

private def box27031_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram235_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_10_gram237_run0 : Option (Grid 12) := box27031_10_gram237_run0Rows.map Grid.ofRows
private theorem box27031_10_gram237_run0_eq : (box27031_10_gram235_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_10_gram237_run0 := by decide +kernel

private theorem box27031_10_gram237_run : box27031_10_gram235_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_10_gram237_run0 :=
  box27031_10_gram237_run0_eq

def box27031_10_gram237 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_10_gram237_checked : box27031_10_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram237_run (by decide +kernel)

def box27031_10_gram235 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram236 box27031_10_gram237
private theorem box27031_10_gram235_checked : box27031_10_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram234_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram235_run box27031_10_gram235_left_eq box27031_10_gram235_right_eq box27031_10_gram236_checked box27031_10_gram237_checked

private def box27031_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram234_right.bind (run row27031Orientation.signs 4 0x7130a27073407320))).map Grid.toRows)
private def box27031_10_gram238_run0 : Option (Grid 12) := box27031_10_gram238_run0Rows.map Grid.ofRows
private theorem box27031_10_gram238_run0_eq : (box27031_10_gram234_right.bind (run row27031Orientation.signs 4 0x7130a27073407320)) = box27031_10_gram238_run0 := by decide +kernel

private theorem box27031_10_gram238_run : box27031_10_gram234_right.bind (run row27031Orientation.signs 4 0x7130a27073407320) = box27031_10_gram238_run0 :=
  box27031_10_gram238_run0_eq

private def box27031_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram238_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram238_left : Option (Grid 12) := box27031_10_gram238_leftRows.map Grid.ofRows
private theorem box27031_10_gram238_left_eq : splitChild? row27031Orientation.signs box27031_10_gram238_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram238_left := by decide +kernel

private def box27031_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram238_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram238_right : Option (Grid 12) := box27031_10_gram238_rightRows.map Grid.ofRows
private theorem box27031_10_gram238_right_eq : splitChild? row27031Orientation.signs box27031_10_gram238_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram238_right := by decide +kernel

private def box27031_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram238_left.bind (run row27031Orientation.signs 17 0x9074907292a092a790a4a97490729071a4707140a430a49771949174a37073407140))).map Grid.toRows)
private def box27031_10_gram239_run0 : Option (Grid 12) := box27031_10_gram239_run0Rows.map Grid.ofRows
private theorem box27031_10_gram239_run0_eq : (box27031_10_gram238_left.bind (run row27031Orientation.signs 17 0x9074907292a092a790a4a97490729071a4707140a430a49771949174a37073407140)) = box27031_10_gram239_run0 := by decide +kernel

private theorem box27031_10_gram239_run : box27031_10_gram238_left.bind (run row27031Orientation.signs 17 0x9074907292a092a790a4a97490729071a4707140a430a49771949174a37073407140) = box27031_10_gram239_run0 :=
  box27031_10_gram239_run0_eq

def box27031_10_gram239 : Tree 12 := .close 17 0x9074907292a092a790a4a97490729071a4707140a430a49771949174a37073407140
private theorem box27031_10_gram239_checked : box27031_10_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram238_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram239_run (by decide +kernel)

private def box27031_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram238_right.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719031a13090a793749174a37073407140))).map Grid.toRows)
private def box27031_10_gram240_run0 : Option (Grid 12) := box27031_10_gram240_run0Rows.map Grid.ofRows
private theorem box27031_10_gram240_run0_eq : (box27031_10_gram238_right.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719031a13090a793749174a37073407140)) = box27031_10_gram240_run0 := by decide +kernel

private theorem box27031_10_gram240_run : box27031_10_gram238_right.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719031a13090a793749174a37073407140) = box27031_10_gram240_run0 :=
  box27031_10_gram240_run0_eq

def box27031_10_gram240 : Tree 12 := .close 13 0x70949074907292a1a9719031a13090a793749174a37073407140
private theorem box27031_10_gram240_checked : box27031_10_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram240_run (by decide +kernel)

def box27031_10_gram238 : Tree 12 := .split 4 0x7130a27073407320 4 7 (-139059443395828) box27031_10_gram239 box27031_10_gram240
private theorem box27031_10_gram238_checked : box27031_10_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram234_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram238_run box27031_10_gram238_left_eq box27031_10_gram238_right_eq box27031_10_gram239_checked box27031_10_gram240_checked

def box27031_10_gram234 : Tree 12 := .split 1 0xa430 0 7 (139059443395827) box27031_10_gram235 box27031_10_gram238
private theorem box27031_10_gram234_checked : box27031_10_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram226_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram234_run box27031_10_gram234_left_eq box27031_10_gram234_right_eq box27031_10_gram235_checked box27031_10_gram238_checked

def box27031_10_gram226 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram227 box27031_10_gram234
private theorem box27031_10_gram226_checked : box27031_10_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram226_run box27031_10_gram226_left_eq box27031_10_gram226_right_eq box27031_10_gram227_checked box27031_10_gram234_checked

def box27031_10_gram212 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box27031_10_gram213 box27031_10_gram226
private theorem box27031_10_gram212_checked : box27031_10_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram211_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram212_run box27031_10_gram212_left_eq box27031_10_gram212_right_eq box27031_10_gram213_checked box27031_10_gram226_checked

private def box27031_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram211_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_10_gram241_run0 : Option (Grid 12) := box27031_10_gram241_run0Rows.map Grid.ofRows
private theorem box27031_10_gram241_run0_eq : (box27031_10_gram211_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram241_run0 := by decide +kernel

private theorem box27031_10_gram241_run : box27031_10_gram211_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram241_run0 :=
  box27031_10_gram241_run0_eq

private def box27031_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram241_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram241_left : Option (Grid 12) := box27031_10_gram241_leftRows.map Grid.ofRows
private theorem box27031_10_gram241_left_eq : splitChild? row27031Orientation.signs box27031_10_gram241_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram241_left := by decide +kernel

private def box27031_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram241_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram241_right : Option (Grid 12) := box27031_10_gram241_rightRows.map Grid.ofRows
private theorem box27031_10_gram241_right_eq : splitChild? row27031Orientation.signs box27031_10_gram241_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram241_right := by decide +kernel

private def box27031_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram241_left.bind (run row27031Orientation.signs 21 0x214021303210429721974273743192313270714021309374917470327431734071307194703232707340))).map Grid.toRows)
private def box27031_10_gram242_run0 : Option (Grid 12) := box27031_10_gram242_run0Rows.map Grid.ofRows
private theorem box27031_10_gram242_run0_eq : (box27031_10_gram241_left.bind (run row27031Orientation.signs 21 0x214021303210429721974273743192313270714021309374917470327431734071307194703232707340)) = box27031_10_gram242_run0 := by decide +kernel

private theorem box27031_10_gram242_run : box27031_10_gram241_left.bind (run row27031Orientation.signs 21 0x214021303210429721974273743192313270714021309374917470327431734071307194703232707340) = box27031_10_gram242_run0 :=
  box27031_10_gram242_run0_eq

def box27031_10_gram242 : Tree 12 := .close 21 0x214021303210429721974273743192313270714021309374917470327431734071307194703232707340
private theorem box27031_10_gram242_checked : box27031_10_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram241_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram242_run (by decide +kernel)

private theorem box27031_10_gram243_run : box27031_10_gram241_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram241_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram241_right

private def box27031_10_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram241_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram243_left : Option (Grid 12) := box27031_10_gram243_leftRows.map Grid.ofRows
private theorem box27031_10_gram243_left_eq : splitChild? row27031Orientation.signs box27031_10_gram241_right 0 0 0 10 (-90626253487276) false = box27031_10_gram243_left := by decide +kernel

private def box27031_10_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram241_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram243_right : Option (Grid 12) := box27031_10_gram243_rightRows.map Grid.ofRows
private theorem box27031_10_gram243_right_eq : splitChild? row27031Orientation.signs box27031_10_gram241_right 0 0 0 10 (-90626253487276) true = box27031_10_gram243_right := by decide +kernel

private def box27031_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram243_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_10_gram244_run0 : Option (Grid 12) := box27031_10_gram244_run0Rows.map Grid.ofRows
private theorem box27031_10_gram244_run0_eq : (box27031_10_gram243_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_10_gram244_run0 := by decide +kernel

private theorem box27031_10_gram244_run : box27031_10_gram243_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_10_gram244_run0 :=
  box27031_10_gram244_run0_eq

private def box27031_10_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram244_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram244_left : Option (Grid 12) := box27031_10_gram244_leftRows.map Grid.ofRows
private theorem box27031_10_gram244_left_eq : splitChild? row27031Orientation.signs box27031_10_gram244_run0 0 0 0 7 (184920933208458) false = box27031_10_gram244_left := by decide +kernel

private def box27031_10_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram244_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram244_right : Option (Grid 12) := box27031_10_gram244_rightRows.map Grid.ofRows
private theorem box27031_10_gram244_right_eq : splitChild? row27031Orientation.signs box27031_10_gram244_run0 0 0 0 7 (184920933208458) true = box27031_10_gram244_right := by decide +kernel

private def box27031_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram244_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270))).map Grid.toRows)
private def box27031_10_gram245_run0 : Option (Grid 12) := box27031_10_gram245_run0Rows.map Grid.ofRows
private theorem box27031_10_gram245_run0_eq : (box27031_10_gram244_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270)) = box27031_10_gram245_run0 := by decide +kernel

private theorem box27031_10_gram245_run : box27031_10_gram244_left.bind (run row27031Orientation.signs 6 0x213032a0a430a130a320a270) = box27031_10_gram245_run0 :=
  box27031_10_gram245_run0_eq

private def box27031_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram245_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram245_left : Option (Grid 12) := box27031_10_gram245_leftRows.map Grid.ofRows
private theorem box27031_10_gram245_left_eq : splitChild? row27031Orientation.signs box27031_10_gram245_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram245_left := by decide +kernel

private def box27031_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram245_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram245_right : Option (Grid 12) := box27031_10_gram245_rightRows.map Grid.ofRows
private theorem box27031_10_gram245_right_eq : splitChild? row27031Orientation.signs box27031_10_gram245_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram245_right := by decide +kernel

private def box27031_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram245_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140))).map Grid.toRows)
private def box27031_10_gram246_run0 : Option (Grid 12) := box27031_10_gram246_run0Rows.map Grid.ofRows
private theorem box27031_10_gram246_run0_eq : (box27031_10_gram245_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140)) = box27031_10_gram246_run0 := by decide +kernel

private theorem box27031_10_gram246_run : box27031_10_gram245_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a97142a032a0a340a497719491747140) = box27031_10_gram246_run0 :=
  box27031_10_gram246_run0_eq

def box27031_10_gram246 : Tree 12 := .close 13 0x432121402130429792a1a97142a032a0a340a497719491747140
private theorem box27031_10_gram246_checked : box27031_10_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram246_run (by decide +kernel)

private def box27031_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram245_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140))).map Grid.toRows)
private def box27031_10_gram247_run0 : Option (Grid 12) := box27031_10_gram247_run0Rows.map Grid.ofRows
private theorem box27031_10_gram247_run0_eq : (box27031_10_gram245_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140)) = box27031_10_gram247_run0 := by decide +kernel

private theorem box27031_10_gram247_run : box27031_10_gram245_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4709174a4717140) = box27031_10_gram247_run0 :=
  box27031_10_gram247_run0_eq

def box27031_10_gram247 : Tree 12 := .close 9 0xa0949074907292a1a971a4709174a4717140
private theorem box27031_10_gram247_checked : box27031_10_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram247_run (by decide +kernel)

def box27031_10_gram245 : Tree 12 := .split 6 0x213032a0a430a130a320a270 4 7 (-139059443395828) box27031_10_gram246 box27031_10_gram247
private theorem box27031_10_gram245_checked : box27031_10_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram244_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram245_run box27031_10_gram245_left_eq box27031_10_gram245_right_eq box27031_10_gram246_checked box27031_10_gram247_checked

private def box27031_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram244_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320))).map Grid.toRows)
private def box27031_10_gram248_run0 : Option (Grid 12) := box27031_10_gram248_run0Rows.map Grid.ofRows
private theorem box27031_10_gram248_run0_eq : (box27031_10_gram244_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320)) = box27031_10_gram248_run0 := by decide +kernel

private theorem box27031_10_gram248_run : box27031_10_gram244_right.bind (run row27031Orientation.signs 9 0x42a0a430a1302130a320a270327073407320) = box27031_10_gram248_run0 :=
  box27031_10_gram248_run0_eq

private def box27031_10_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram248_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram248_left : Option (Grid 12) := box27031_10_gram248_leftRows.map Grid.ofRows
private theorem box27031_10_gram248_left_eq : splitChild? row27031Orientation.signs box27031_10_gram248_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram248_left := by decide +kernel

private def box27031_10_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram248_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram248_right : Option (Grid 12) := box27031_10_gram248_rightRows.map Grid.ofRows
private theorem box27031_10_gram248_right_eq : splitChild? row27031Orientation.signs box27031_10_gram248_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram248_right := by decide +kernel

private def box27031_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram248_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_10_gram249_run0 : Option (Grid 12) := box27031_10_gram249_run0Rows.map Grid.ofRows
private theorem box27031_10_gram249_run0_eq : (box27031_10_gram248_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_10_gram249_run0 := by decide +kernel

private theorem box27031_10_gram249_run : box27031_10_gram248_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_10_gram249_run0 :=
  box27031_10_gram249_run0_eq

def box27031_10_gram249 : Tree 12 := .close 1 0x7043
private theorem box27031_10_gram249_checked : box27031_10_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram248_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram249_run (by decide +kernel)

private def box27031_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram248_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_10_gram250_run0 : Option (Grid 12) := box27031_10_gram250_run0Rows.map Grid.ofRows
private theorem box27031_10_gram250_run0_eq : (box27031_10_gram248_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_10_gram250_run0 := by decide +kernel

private theorem box27031_10_gram250_run : box27031_10_gram248_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_10_gram250_run0 :=
  box27031_10_gram250_run0_eq

def box27031_10_gram250 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_10_gram250_checked : box27031_10_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram248_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram250_run (by decide +kernel)

def box27031_10_gram248 : Tree 12 := .split 9 0x42a0a430a1302130a320a270327073407320 4 7 (-139059443395828) box27031_10_gram249 box27031_10_gram250
private theorem box27031_10_gram248_checked : box27031_10_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram244_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram248_run box27031_10_gram248_left_eq box27031_10_gram248_right_eq box27031_10_gram249_checked box27031_10_gram250_checked

def box27031_10_gram244 : Tree 12 := .split 1 0xa310 0 7 (184920933208458) box27031_10_gram245 box27031_10_gram248
private theorem box27031_10_gram244_checked : box27031_10_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram243_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram244_run box27031_10_gram244_left_eq box27031_10_gram244_right_eq box27031_10_gram245_checked box27031_10_gram248_checked

private def box27031_10_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram243_right.bind (run row27031Orientation.signs 4 0x427332a0a270a340))).map Grid.toRows)
private def box27031_10_gram251_run0 : Option (Grid 12) := box27031_10_gram251_run0Rows.map Grid.ofRows
private theorem box27031_10_gram251_run0_eq : (box27031_10_gram243_right.bind (run row27031Orientation.signs 4 0x427332a0a270a340)) = box27031_10_gram251_run0 := by decide +kernel

private theorem box27031_10_gram251_run : box27031_10_gram243_right.bind (run row27031Orientation.signs 4 0x427332a0a270a340) = box27031_10_gram251_run0 :=
  box27031_10_gram251_run0_eq

private def box27031_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram251_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram251_left : Option (Grid 12) := box27031_10_gram251_leftRows.map Grid.ofRows
private theorem box27031_10_gram251_left_eq : splitChild? row27031Orientation.signs box27031_10_gram251_run0 0 0 0 7 (184920933208458) false = box27031_10_gram251_left := by decide +kernel

private def box27031_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram251_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram251_right : Option (Grid 12) := box27031_10_gram251_rightRows.map Grid.ofRows
private theorem box27031_10_gram251_right_eq : splitChild? row27031Orientation.signs box27031_10_gram251_run0 0 0 0 7 (184920933208458) true = box27031_10_gram251_right := by decide +kernel

private def box27031_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram251_left.bind (run row27031Orientation.signs 5 0x213042a0a430a130a270))).map Grid.toRows)
private def box27031_10_gram252_run0 : Option (Grid 12) := box27031_10_gram252_run0Rows.map Grid.ofRows
private theorem box27031_10_gram252_run0_eq : (box27031_10_gram251_left.bind (run row27031Orientation.signs 5 0x213042a0a430a130a270)) = box27031_10_gram252_run0 := by decide +kernel

private theorem box27031_10_gram252_run : box27031_10_gram251_left.bind (run row27031Orientation.signs 5 0x213042a0a430a130a270) = box27031_10_gram252_run0 :=
  box27031_10_gram252_run0_eq

private def box27031_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram252_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram252_left : Option (Grid 12) := box27031_10_gram252_leftRows.map Grid.ofRows
private theorem box27031_10_gram252_left_eq : splitChild? row27031Orientation.signs box27031_10_gram252_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram252_left := by decide +kernel

private def box27031_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram252_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram252_right : Option (Grid 12) := box27031_10_gram252_rightRows.map Grid.ofRows
private theorem box27031_10_gram252_right_eq : splitChild? row27031Orientation.signs box27031_10_gram252_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram252_right := by decide +kernel

private def box27031_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram252_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_10_gram253_run0 : Option (Grid 12) := box27031_10_gram253_run0Rows.map Grid.ofRows
private theorem box27031_10_gram253_run0_eq : (box27031_10_gram252_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140)) = box27031_10_gram253_run0 := by decide +kernel

private theorem box27031_10_gram253_run : box27031_10_gram252_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140) = box27031_10_gram253_run0 :=
  box27031_10_gram253_run0_eq

def box27031_10_gram253 : Tree 12 := .close 12 0x42104297219792a1a9712130917432a0a3407194a4707140
private theorem box27031_10_gram253_checked : box27031_10_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram253_run (by decide +kernel)

private def box27031_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram252_right.bind (run row27031Orientation.signs 9 0x429792a1a971a1309174a370427073407140))).map Grid.toRows)
private def box27031_10_gram254_run0 : Option (Grid 12) := box27031_10_gram254_run0Rows.map Grid.ofRows
private theorem box27031_10_gram254_run0_eq : (box27031_10_gram252_right.bind (run row27031Orientation.signs 9 0x429792a1a971a1309174a370427073407140)) = box27031_10_gram254_run0 := by decide +kernel

private theorem box27031_10_gram254_run : box27031_10_gram252_right.bind (run row27031Orientation.signs 9 0x429792a1a971a1309174a370427073407140) = box27031_10_gram254_run0 :=
  box27031_10_gram254_run0_eq

def box27031_10_gram254 : Tree 12 := .close 9 0x429792a1a971a1309174a370427073407140
private theorem box27031_10_gram254_checked : box27031_10_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram254_run (by decide +kernel)

def box27031_10_gram252 : Tree 12 := .split 5 0x213042a0a430a130a270 4 7 (-139059443395828) box27031_10_gram253 box27031_10_gram254
private theorem box27031_10_gram252_checked : box27031_10_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram252_run box27031_10_gram252_left_eq box27031_10_gram252_right_eq box27031_10_gram253_checked box27031_10_gram254_checked

private def box27031_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram251_right.bind (run row27031Orientation.signs 17 0x923121309174217332a0a270a3407340713070a2a470a2707340937470a2a2707320))).map Grid.toRows)
private def box27031_10_gram255_run0 : Option (Grid 12) := box27031_10_gram255_run0Rows.map Grid.ofRows
private theorem box27031_10_gram255_run0_eq : (box27031_10_gram251_right.bind (run row27031Orientation.signs 17 0x923121309174217332a0a270a3407340713070a2a470a2707340937470a2a2707320)) = box27031_10_gram255_run0 := by decide +kernel

private theorem box27031_10_gram255_run : box27031_10_gram251_right.bind (run row27031Orientation.signs 17 0x923121309174217332a0a270a3407340713070a2a470a2707340937470a2a2707320) = box27031_10_gram255_run0 :=
  box27031_10_gram255_run0_eq

private def box27031_10_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram255_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram255_left : Option (Grid 12) := box27031_10_gram255_leftRows.map Grid.ofRows
private theorem box27031_10_gram255_left_eq : splitChild? row27031Orientation.signs box27031_10_gram255_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram255_left := by decide +kernel

private def box27031_10_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram255_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram255_right : Option (Grid 12) := box27031_10_gram255_rightRows.map Grid.ofRows
private theorem box27031_10_gram255_right_eq : splitChild? row27031Orientation.signs box27031_10_gram255_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram255_right := by decide +kernel

private def box27031_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram255_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_10_gram256_run0 : Option (Grid 12) := box27031_10_gram256_run0Rows.map Grid.ofRows
private theorem box27031_10_gram256_run0_eq : (box27031_10_gram255_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_10_gram256_run0 := by decide +kernel

private theorem box27031_10_gram256_run : box27031_10_gram255_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_10_gram256_run0 :=
  box27031_10_gram256_run0_eq

def box27031_10_gram256 : Tree 12 := .close 1 0x7043
private theorem box27031_10_gram256_checked : box27031_10_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram255_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram256_run (by decide +kernel)

private def box27031_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram255_right.bind (run row27031Orientation.signs 11 0x42979231423132a0a340a42042979374917421737140))).map Grid.toRows)
private def box27031_10_gram257_run0 : Option (Grid 12) := box27031_10_gram257_run0Rows.map Grid.ofRows
private theorem box27031_10_gram257_run0_eq : (box27031_10_gram255_right.bind (run row27031Orientation.signs 11 0x42979231423132a0a340a42042979374917421737140)) = box27031_10_gram257_run0 := by decide +kernel

private theorem box27031_10_gram257_run : box27031_10_gram255_right.bind (run row27031Orientation.signs 11 0x42979231423132a0a340a42042979374917421737140) = box27031_10_gram257_run0 :=
  box27031_10_gram257_run0_eq

def box27031_10_gram257 : Tree 12 := .close 11 0x42979231423132a0a340a42042979374917421737140
private theorem box27031_10_gram257_checked : box27031_10_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram255_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram257_run (by decide +kernel)

def box27031_10_gram255 : Tree 12 := .split 17 0x923121309174217332a0a270a3407340713070a2a470a2707340937470a2a2707320 4 7 (-139059443395828) box27031_10_gram256 box27031_10_gram257
private theorem box27031_10_gram255_checked : box27031_10_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram251_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram255_run box27031_10_gram255_left_eq box27031_10_gram255_right_eq box27031_10_gram256_checked box27031_10_gram257_checked

def box27031_10_gram251 : Tree 12 := .split 4 0x427332a0a270a340 0 7 (184920933208458) box27031_10_gram252 box27031_10_gram255
private theorem box27031_10_gram251_checked : box27031_10_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram243_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram251_run box27031_10_gram251_left_eq box27031_10_gram251_right_eq box27031_10_gram252_checked box27031_10_gram255_checked

def box27031_10_gram243 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram244 box27031_10_gram251
private theorem box27031_10_gram243_checked : box27031_10_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram241_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram243_run box27031_10_gram243_left_eq box27031_10_gram243_right_eq box27031_10_gram244_checked box27031_10_gram251_checked

def box27031_10_gram241 : Tree 12 := .split 1 0x7320 4 7 (-161990188302143) box27031_10_gram242 box27031_10_gram243
private theorem box27031_10_gram241_checked : box27031_10_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram211_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram241_run box27031_10_gram241_left_eq box27031_10_gram241_right_eq box27031_10_gram242_checked box27031_10_gram243_checked

def box27031_10_gram211 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27031_10_gram212 box27031_10_gram241
private theorem box27031_10_gram211_checked : box27031_10_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram210_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram211_run box27031_10_gram211_left_eq box27031_10_gram211_right_eq box27031_10_gram212_checked box27031_10_gram241_checked

private theorem box27031_10_gram258_run : box27031_10_gram210_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram210_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram210_right

private def box27031_10_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram258_left : Option (Grid 12) := box27031_10_gram258_leftRows.map Grid.ofRows
private theorem box27031_10_gram258_left_eq : splitChild? row27031Orientation.signs box27031_10_gram210_right 0 0 0 7 (161990188302143) false = box27031_10_gram258_left := by decide +kernel

private def box27031_10_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram210_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram258_right : Option (Grid 12) := box27031_10_gram258_rightRows.map Grid.ofRows
private theorem box27031_10_gram258_right_eq : splitChild? row27031Orientation.signs box27031_10_gram210_right 0 0 0 7 (161990188302143) true = box27031_10_gram258_right := by decide +kernel

private def box27031_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram258_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_10_gram259_run0 : Option (Grid 12) := box27031_10_gram259_run0Rows.map Grid.ofRows
private theorem box27031_10_gram259_run0_eq : (box27031_10_gram258_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_10_gram259_run0 := by decide +kernel

private theorem box27031_10_gram259_run : box27031_10_gram258_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_10_gram259_run0 :=
  box27031_10_gram259_run0_eq

private def box27031_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram259_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram259_left : Option (Grid 12) := box27031_10_gram259_leftRows.map Grid.ofRows
private theorem box27031_10_gram259_left_eq : splitChild? row27031Orientation.signs box27031_10_gram259_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram259_left := by decide +kernel

private def box27031_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram259_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram259_right : Option (Grid 12) := box27031_10_gram259_rightRows.map Grid.ofRows
private theorem box27031_10_gram259_right_eq : splitChild? row27031Orientation.signs box27031_10_gram259_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram259_right := by decide +kernel

private def box27031_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram259_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_10_gram260_run0 : Option (Grid 12) := box27031_10_gram260_run0Rows.map Grid.ofRows
private theorem box27031_10_gram260_run0_eq : (box27031_10_gram259_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_10_gram260_run0 := by decide +kernel

private theorem box27031_10_gram260_run : box27031_10_gram259_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_10_gram260_run0 :=
  box27031_10_gram260_run0_eq

private def box27031_10_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram260_run0 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram260_left : Option (Grid 12) := box27031_10_gram260_leftRows.map Grid.ofRows
private theorem box27031_10_gram260_left_eq : splitChild? row27031Orientation.signs box27031_10_gram260_run0 0 0 0 10 (-43736083636276) false = box27031_10_gram260_left := by decide +kernel

private def box27031_10_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram260_run0 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram260_right : Option (Grid 12) := box27031_10_gram260_rightRows.map Grid.ofRows
private theorem box27031_10_gram260_right_eq : splitChild? row27031Orientation.signs box27031_10_gram260_run0 0 0 0 10 (-43736083636276) true = box27031_10_gram260_right := by decide +kernel

private def box27031_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram260_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_10_gram261_run0 : Option (Grid 12) := box27031_10_gram261_run0Rows.map Grid.ofRows
private theorem box27031_10_gram261_run0_eq : (box27031_10_gram260_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_10_gram261_run0 := by decide +kernel

private theorem box27031_10_gram261_run : box27031_10_gram260_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_10_gram261_run0 :=
  box27031_10_gram261_run0_eq

private def box27031_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram261_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram261_left : Option (Grid 12) := box27031_10_gram261_leftRows.map Grid.ofRows
private theorem box27031_10_gram261_left_eq : splitChild? row27031Orientation.signs box27031_10_gram261_run0 0 0 0 7 (139059443395827) false = box27031_10_gram261_left := by decide +kernel

private def box27031_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram261_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram261_right : Option (Grid 12) := box27031_10_gram261_rightRows.map Grid.ofRows
private theorem box27031_10_gram261_right_eq : splitChild? row27031Orientation.signs box27031_10_gram261_run0 0 0 0 7 (139059443395827) true = box27031_10_gram261_right := by decide +kernel

private def box27031_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram261_left.bind (run row27031Orientation.signs 2 0x32a0a270))).map Grid.toRows)
private def box27031_10_gram262_run0 : Option (Grid 12) := box27031_10_gram262_run0Rows.map Grid.ofRows
private theorem box27031_10_gram262_run0_eq : (box27031_10_gram261_left.bind (run row27031Orientation.signs 2 0x32a0a270)) = box27031_10_gram262_run0 := by decide +kernel

private theorem box27031_10_gram262_run : box27031_10_gram261_left.bind (run row27031Orientation.signs 2 0x32a0a270) = box27031_10_gram262_run0 :=
  box27031_10_gram262_run0_eq

private def box27031_10_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram262_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram262_left : Option (Grid 12) := box27031_10_gram262_leftRows.map Grid.ofRows
private theorem box27031_10_gram262_left_eq : splitChild? row27031Orientation.signs box27031_10_gram262_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram262_left := by decide +kernel

private def box27031_10_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram262_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram262_right : Option (Grid 12) := box27031_10_gram262_rightRows.map Grid.ofRows
private theorem box27031_10_gram262_right_eq : splitChild? row27031Orientation.signs box27031_10_gram262_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram262_right := by decide +kernel

private def box27031_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram262_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a491749072a97190717194a47073407140))).map Grid.toRows)
private def box27031_10_gram263_run0 : Option (Grid 12) := box27031_10_gram263_run0Rows.map Grid.ofRows
private theorem box27031_10_gram263_run0_eq : (box27031_10_gram262_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a491749072a97190717194a47073407140)) = box27031_10_gram263_run0 := by decide +kernel

private theorem box27031_10_gram263_run : box27031_10_gram262_left.bind (run row27031Orientation.signs 14 0x904393729072934192a090a491749072a97190717194a47073407140) = box27031_10_gram263_run0 :=
  box27031_10_gram263_run0_eq

def box27031_10_gram263 : Tree 12 := .close 14 0x904393729072934192a090a491749072a97190717194a47073407140
private theorem box27031_10_gram263_checked : box27031_10_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram262_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram263_run (by decide +kernel)

private def box27031_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram262_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140))).map Grid.toRows)
private def box27031_10_gram264_run0 : Option (Grid 12) := box27031_10_gram264_run0Rows.map Grid.ofRows
private theorem box27031_10_gram264_run0_eq : (box27031_10_gram262_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140)) = box27031_10_gram264_run0 := by decide +kernel

private theorem box27031_10_gram264_run : box27031_10_gram262_right.bind (run row27031Orientation.signs 13 0x904393729072934192a0a97090a4a97491749071a47073407140) = box27031_10_gram264_run0 :=
  box27031_10_gram264_run0_eq

def box27031_10_gram264 : Tree 12 := .close 13 0x904393729072934192a0a97090a4a97491749071a47073407140
private theorem box27031_10_gram264_checked : box27031_10_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram264_run (by decide +kernel)

def box27031_10_gram262 : Tree 12 := .split 2 0x32a0a270 4 7 (-184920933208459) box27031_10_gram263 box27031_10_gram264
private theorem box27031_10_gram262_checked : box27031_10_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram261_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram262_run box27031_10_gram262_left_eq box27031_10_gram262_right_eq box27031_10_gram263_checked box27031_10_gram264_checked

private def box27031_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram261_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a490a340a4204297907292a090a79072a97192a79174a97142a0a2707140))).map Grid.toRows)
private def box27031_10_gram265_run0 : Option (Grid 12) := box27031_10_gram265_run0Rows.map Grid.ofRows
private theorem box27031_10_gram265_run0_eq : (box27031_10_gram261_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a490a340a4204297907292a090a79072a97192a79174a97142a0a2707140)) = box27031_10_gram265_run0 := by decide +kernel

private theorem box27031_10_gram265_run : box27031_10_gram261_right.bind (run row27031Orientation.signs 21 0x21402130429792a4214332a0a490a340a4204297907292a090a79072a97192a79174a97142a0a2707140) = box27031_10_gram265_run0 :=
  box27031_10_gram265_run0_eq

def box27031_10_gram265 : Tree 12 := .close 21 0x21402130429792a4214332a0a490a340a4204297907292a090a79072a97192a79174a97142a0a2707140
private theorem box27031_10_gram265_checked : box27031_10_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram261_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram265_run (by decide +kernel)

def box27031_10_gram261 : Tree 12 := .split 3 0xa130a340a430 0 7 (139059443395827) box27031_10_gram262 box27031_10_gram265
private theorem box27031_10_gram261_checked : box27031_10_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram260_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram261_run box27031_10_gram261_left_eq box27031_10_gram261_right_eq box27031_10_gram262_checked box27031_10_gram265_checked

private def box27031_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram260_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram266_run0 : Option (Grid 12) := box27031_10_gram266_run0Rows.map Grid.ofRows
private theorem box27031_10_gram266_run0_eq : (box27031_10_gram260_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram266_run0 := by decide +kernel

private theorem box27031_10_gram266_run : box27031_10_gram260_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram266_run0 :=
  box27031_10_gram266_run0_eq

private def box27031_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram266_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram266_left : Option (Grid 12) := box27031_10_gram266_leftRows.map Grid.ofRows
private theorem box27031_10_gram266_left_eq : splitChild? row27031Orientation.signs box27031_10_gram266_run0 0 0 0 7 (139059443395827) false = box27031_10_gram266_left := by decide +kernel

private def box27031_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram266_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram266_right : Option (Grid 12) := box27031_10_gram266_rightRows.map Grid.ofRows
private theorem box27031_10_gram266_right_eq : splitChild? row27031Orientation.signs box27031_10_gram266_run0 0 0 0 7 (139059443395827) true = box27031_10_gram266_right := by decide +kernel

private def box27031_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram266_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram267_run0 : Option (Grid 12) := box27031_10_gram267_run0Rows.map Grid.ofRows
private theorem box27031_10_gram267_run0_eq : (box27031_10_gram266_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram267_run0 := by decide +kernel

private theorem box27031_10_gram267_run : box27031_10_gram266_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram267_run0 :=
  box27031_10_gram267_run0_eq

private def box27031_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram267_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram267_left : Option (Grid 12) := box27031_10_gram267_leftRows.map Grid.ofRows
private theorem box27031_10_gram267_left_eq : splitChild? row27031Orientation.signs box27031_10_gram267_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram267_left := by decide +kernel

private def box27031_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram267_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram267_right : Option (Grid 12) := box27031_10_gram267_rightRows.map Grid.ofRows
private theorem box27031_10_gram267_right_eq : splitChild? row27031Orientation.signs box27031_10_gram267_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram267_right := by decide +kernel

private def box27031_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram267_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470))).map Grid.toRows)
private def box27031_10_gram268_run0 : Option (Grid 12) := box27031_10_gram268_run0Rows.map Grid.ofRows
private theorem box27031_10_gram268_run0_eq : (box27031_10_gram267_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470)) = box27031_10_gram268_run0 := by decide +kernel

private theorem box27031_10_gram268_run : box27031_10_gram267_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470) = box27031_10_gram268_run0 :=
  box27031_10_gram268_run0_eq

def box27031_10_gram268 : Tree 12 := .close 5 0xa094907292a7a974a470
private theorem box27031_10_gram268_checked : box27031_10_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram267_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram268_run (by decide +kernel)

private def box27031_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram267_right.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram269_run0 : Option (Grid 12) := box27031_10_gram269_run0Rows.map Grid.ofRows
private theorem box27031_10_gram269_run0_eq : (box27031_10_gram267_right.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140)) = box27031_10_gram269_run0 := by decide +kernel

private theorem box27031_10_gram269_run : box27031_10_gram267_right.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140) = box27031_10_gram269_run0 :=
  box27031_10_gram269_run0_eq

def box27031_10_gram269 : Tree 12 := .close 9 0x9074907292a092a790a4a9749071a4707140
private theorem box27031_10_gram269_checked : box27031_10_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram267_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram269_run (by decide +kernel)

def box27031_10_gram267 : Tree 12 := .split 1 0xa270 4 7 (-184920933208459) box27031_10_gram268 box27031_10_gram269
private theorem box27031_10_gram267_checked : box27031_10_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram266_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram267_run box27031_10_gram267_left_eq box27031_10_gram267_right_eq box27031_10_gram268_checked box27031_10_gram269_checked

private def box27031_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram266_right.bind (run row27031Orientation.signs 10 0xa240429792a0907292a790a4a9749071a470a270))).map Grid.toRows)
private def box27031_10_gram270_run0 : Option (Grid 12) := box27031_10_gram270_run0Rows.map Grid.ofRows
private theorem box27031_10_gram270_run0_eq : (box27031_10_gram266_right.bind (run row27031Orientation.signs 10 0xa240429792a0907292a790a4a9749071a470a270)) = box27031_10_gram270_run0 := by decide +kernel

private theorem box27031_10_gram270_run : box27031_10_gram266_right.bind (run row27031Orientation.signs 10 0xa240429792a0907292a790a4a9749071a470a270) = box27031_10_gram270_run0 :=
  box27031_10_gram270_run0_eq

def box27031_10_gram270 : Tree 12 := .close 10 0xa240429792a0907292a790a4a9749071a470a270
private theorem box27031_10_gram270_checked : box27031_10_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram266_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram270_run (by decide +kernel)

def box27031_10_gram266 : Tree 12 := .split 1 0xa430 0 7 (139059443395827) box27031_10_gram267 box27031_10_gram270
private theorem box27031_10_gram266_checked : box27031_10_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram260_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram266_run box27031_10_gram266_left_eq box27031_10_gram266_right_eq box27031_10_gram267_checked box27031_10_gram270_checked

def box27031_10_gram260 : Tree 12 := .split 5 0x917442a7a49771947140 0 10 (-43736083636276) box27031_10_gram261 box27031_10_gram266
private theorem box27031_10_gram260_checked : box27031_10_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram259_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram260_run box27031_10_gram260_left_eq box27031_10_gram260_right_eq box27031_10_gram261_checked box27031_10_gram266_checked

private theorem box27031_10_gram271_run : box27031_10_gram259_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram259_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram259_right

private def box27031_10_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram259_right 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram271_left : Option (Grid 12) := box27031_10_gram271_leftRows.map Grid.ofRows
private theorem box27031_10_gram271_left_eq : splitChild? row27031Orientation.signs box27031_10_gram259_right 0 0 0 10 (-43736083636276) false = box27031_10_gram271_left := by decide +kernel

private def box27031_10_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram259_right 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram271_right : Option (Grid 12) := box27031_10_gram271_rightRows.map Grid.ofRows
private theorem box27031_10_gram271_right_eq : splitChild? row27031Orientation.signs box27031_10_gram259_right 0 0 0 10 (-43736083636276) true = box27031_10_gram271_right := by decide +kernel

private def box27031_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram271_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram272_run0 : Option (Grid 12) := box27031_10_gram272_run0Rows.map Grid.ofRows
private theorem box27031_10_gram272_run0_eq : (box27031_10_gram271_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram272_run0 := by decide +kernel

private theorem box27031_10_gram272_run : box27031_10_gram271_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram272_run0 :=
  box27031_10_gram272_run0_eq

private def box27031_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram272_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram272_left : Option (Grid 12) := box27031_10_gram272_leftRows.map Grid.ofRows
private theorem box27031_10_gram272_left_eq : splitChild? row27031Orientation.signs box27031_10_gram272_run0 0 0 0 7 (139059443395827) false = box27031_10_gram272_left := by decide +kernel

private def box27031_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram272_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram272_right : Option (Grid 12) := box27031_10_gram272_rightRows.map Grid.ofRows
private theorem box27031_10_gram272_right_eq : splitChild? row27031Orientation.signs box27031_10_gram272_run0 0 0 0 7 (139059443395827) true = box27031_10_gram272_right := by decide +kernel

private def box27031_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram272_left.bind (run row27031Orientation.signs 18 0x72407420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140))).map Grid.toRows)
private def box27031_10_gram273_run0 : Option (Grid 12) := box27031_10_gram273_run0Rows.map Grid.ofRows
private theorem box27031_10_gram273_run0_eq : (box27031_10_gram272_left.bind (run row27031Orientation.signs 18 0x72407420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140)) = box27031_10_gram273_run0 := by decide +kernel

private theorem box27031_10_gram273_run : box27031_10_gram272_left.bind (run row27031Orientation.signs 18 0x72407420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140) = box27031_10_gram273_run0 :=
  box27031_10_gram273_run0_eq

def box27031_10_gram273 : Tree 12 := .close 18 0x72407420429792a1a97171407130917473a0a340a1402140713042a0a470a27073407140
private theorem box27031_10_gram273_checked : box27031_10_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram272_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram273_run (by decide +kernel)

private def box27031_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram272_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram274_run0 : Option (Grid 12) := box27031_10_gram274_run0Rows.map Grid.ofRows
private theorem box27031_10_gram274_run0_eq : (box27031_10_gram272_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram274_run0 := by decide +kernel

private theorem box27031_10_gram274_run : box27031_10_gram272_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram274_run0 :=
  box27031_10_gram274_run0_eq

private def box27031_10_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram274_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram274_left : Option (Grid 12) := box27031_10_gram274_leftRows.map Grid.ofRows
private theorem box27031_10_gram274_left_eq : splitChild? row27031Orientation.signs box27031_10_gram274_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram274_left := by decide +kernel

private def box27031_10_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram274_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram274_right : Option (Grid 12) := box27031_10_gram274_rightRows.map Grid.ofRows
private theorem box27031_10_gram274_right_eq : splitChild? row27031Orientation.signs box27031_10_gram274_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram274_right := by decide +kernel

private def box27031_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram274_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_10_gram275_run0 : Option (Grid 12) := box27031_10_gram275_run0Rows.map Grid.ofRows
private theorem box27031_10_gram275_run0_eq : (box27031_10_gram274_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_10_gram275_run0 := by decide +kernel

private theorem box27031_10_gram275_run : box27031_10_gram274_left.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_10_gram275_run0 :=
  box27031_10_gram275_run0_eq

def box27031_10_gram275 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_10_gram275_checked : box27031_10_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram274_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram275_run (by decide +kernel)

private def box27031_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram274_right.bind (run row27031Orientation.signs 11 0x927492a1a971a140214042979274917442a0a4707140))).map Grid.toRows)
private def box27031_10_gram276_run0 : Option (Grid 12) := box27031_10_gram276_run0Rows.map Grid.ofRows
private theorem box27031_10_gram276_run0_eq : (box27031_10_gram274_right.bind (run row27031Orientation.signs 11 0x927492a1a971a140214042979274917442a0a4707140)) = box27031_10_gram276_run0 := by decide +kernel

private theorem box27031_10_gram276_run : box27031_10_gram274_right.bind (run row27031Orientation.signs 11 0x927492a1a971a140214042979274917442a0a4707140) = box27031_10_gram276_run0 :=
  box27031_10_gram276_run0_eq

def box27031_10_gram276 : Tree 12 := .close 11 0x927492a1a971a140214042979274917442a0a4707140
private theorem box27031_10_gram276_checked : box27031_10_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram274_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram276_run (by decide +kernel)

def box27031_10_gram274 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram275 box27031_10_gram276
private theorem box27031_10_gram274_checked : box27031_10_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram272_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram274_run box27031_10_gram274_left_eq box27031_10_gram274_right_eq box27031_10_gram275_checked box27031_10_gram276_checked

def box27031_10_gram272 : Tree 12 := .split 1 0xa430 0 7 (139059443395827) box27031_10_gram273 box27031_10_gram274
private theorem box27031_10_gram272_checked : box27031_10_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram271_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram272_run box27031_10_gram272_left_eq box27031_10_gram272_right_eq box27031_10_gram273_checked box27031_10_gram274_checked

private def box27031_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram271_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram277_run0 : Option (Grid 12) := box27031_10_gram277_run0Rows.map Grid.ofRows
private theorem box27031_10_gram277_run0_eq : (box27031_10_gram271_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram277_run0 := by decide +kernel

private theorem box27031_10_gram277_run : box27031_10_gram271_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram277_run0 :=
  box27031_10_gram277_run0_eq

private def box27031_10_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram277_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram277_left : Option (Grid 12) := box27031_10_gram277_leftRows.map Grid.ofRows
private theorem box27031_10_gram277_left_eq : splitChild? row27031Orientation.signs box27031_10_gram277_run0 0 0 0 7 (139059443395827) false = box27031_10_gram277_left := by decide +kernel

private def box27031_10_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram277_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram277_right : Option (Grid 12) := box27031_10_gram277_rightRows.map Grid.ofRows
private theorem box27031_10_gram277_right_eq : splitChild? row27031Orientation.signs box27031_10_gram277_run0 0 0 0 7 (139059443395827) true = box27031_10_gram277_right := by decide +kernel

private def box27031_10_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram277_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97191747140713073a0a340a140214042a0a470a2707340))).map Grid.toRows)
private def box27031_10_gram278_run0 : Option (Grid 12) := box27031_10_gram278_run0Rows.map Grid.ofRows
private theorem box27031_10_gram278_run0_eq : (box27031_10_gram277_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97191747140713073a0a340a140214042a0a470a2707340)) = box27031_10_gram278_run0 := by decide +kernel

private theorem box27031_10_gram278_run : box27031_10_gram277_left.bind (run row27031Orientation.signs 15 0x7420429792a1a97191747140713073a0a340a140214042a0a470a2707340) = box27031_10_gram278_run0 :=
  box27031_10_gram278_run0_eq

def box27031_10_gram278 : Tree 12 := .close 15 0x7420429792a1a97191747140713073a0a340a140214042a0a470a2707340
private theorem box27031_10_gram278_checked : box27031_10_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram277_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram278_run (by decide +kernel)

private def box27031_10_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram277_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram279_run0 : Option (Grid 12) := box27031_10_gram279_run0Rows.map Grid.ofRows
private theorem box27031_10_gram279_run0_eq : (box27031_10_gram277_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram279_run0 := by decide +kernel

private theorem box27031_10_gram279_run : box27031_10_gram277_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram279_run0 :=
  box27031_10_gram279_run0_eq

private def box27031_10_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram279_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram279_left : Option (Grid 12) := box27031_10_gram279_leftRows.map Grid.ofRows
private theorem box27031_10_gram279_left_eq : splitChild? row27031Orientation.signs box27031_10_gram279_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram279_left := by decide +kernel

private def box27031_10_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram279_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram279_right : Option (Grid 12) := box27031_10_gram279_rightRows.map Grid.ofRows
private theorem box27031_10_gram279_right_eq : splitChild? row27031Orientation.signs box27031_10_gram279_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram279_right := by decide +kernel

private def box27031_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram279_left.bind (run row27031Orientation.signs 7 0x429792a092a790a7a97442a0a470))).map Grid.toRows)
private def box27031_10_gram280_run0 : Option (Grid 12) := box27031_10_gram280_run0Rows.map Grid.ofRows
private theorem box27031_10_gram280_run0_eq : (box27031_10_gram279_left.bind (run row27031Orientation.signs 7 0x429792a092a790a7a97442a0a470)) = box27031_10_gram280_run0 := by decide +kernel

private theorem box27031_10_gram280_run : box27031_10_gram279_left.bind (run row27031Orientation.signs 7 0x429792a092a790a7a97442a0a470) = box27031_10_gram280_run0 :=
  box27031_10_gram280_run0_eq

def box27031_10_gram280 : Tree 12 := .close 7 0x429792a092a790a7a97442a0a470
private theorem box27031_10_gram280_checked : box27031_10_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram279_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram280_run (by decide +kernel)

private def box27031_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram279_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749074a470))).map Grid.toRows)
private def box27031_10_gram281_run0 : Option (Grid 12) := box27031_10_gram281_run0Rows.map Grid.ofRows
private theorem box27031_10_gram281_run0_eq : (box27031_10_gram279_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749074a470)) = box27031_10_gram281_run0 := by decide +kernel

private theorem box27031_10_gram281_run : box27031_10_gram279_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749074a470) = box27031_10_gram281_run0 :=
  box27031_10_gram281_run0_eq

def box27031_10_gram281 : Tree 12 := .close 7 0x9074907292a790a4a9749074a470
private theorem box27031_10_gram281_checked : box27031_10_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram279_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram281_run (by decide +kernel)

def box27031_10_gram279 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram280 box27031_10_gram281
private theorem box27031_10_gram279_checked : box27031_10_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram277_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram279_run box27031_10_gram279_left_eq box27031_10_gram279_right_eq box27031_10_gram280_checked box27031_10_gram281_checked

def box27031_10_gram277 : Tree 12 := .split 1 0xa430 0 7 (139059443395827) box27031_10_gram278 box27031_10_gram279
private theorem box27031_10_gram277_checked : box27031_10_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram271_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram277_run box27031_10_gram277_left_eq box27031_10_gram277_right_eq box27031_10_gram278_checked box27031_10_gram279_checked

def box27031_10_gram271 : Tree 12 := .split 0 0x0 0 10 (-43736083636276) box27031_10_gram272 box27031_10_gram277
private theorem box27031_10_gram271_checked : box27031_10_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram259_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram271_run box27031_10_gram271_left_eq box27031_10_gram271_right_eq box27031_10_gram272_checked box27031_10_gram277_checked

def box27031_10_gram259 : Tree 12 := .split 1 0x9072 4 7 (-161990188302143) box27031_10_gram260 box27031_10_gram271
private theorem box27031_10_gram259_checked : box27031_10_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram258_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram259_run box27031_10_gram259_left_eq box27031_10_gram259_right_eq box27031_10_gram260_checked box27031_10_gram271_checked

private def box27031_10_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram258_right.bind (run row27031Orientation.signs 3 0xa072a2707320))).map Grid.toRows)
private def box27031_10_gram282_run0 : Option (Grid 12) := box27031_10_gram282_run0Rows.map Grid.ofRows
private theorem box27031_10_gram282_run0_eq : (box27031_10_gram258_right.bind (run row27031Orientation.signs 3 0xa072a2707320)) = box27031_10_gram282_run0 := by decide +kernel

private theorem box27031_10_gram282_run : box27031_10_gram258_right.bind (run row27031Orientation.signs 3 0xa072a2707320) = box27031_10_gram282_run0 :=
  box27031_10_gram282_run0_eq

private def box27031_10_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram282_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram282_left : Option (Grid 12) := box27031_10_gram282_leftRows.map Grid.ofRows
private theorem box27031_10_gram282_left_eq : splitChild? row27031Orientation.signs box27031_10_gram282_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram282_left := by decide +kernel

private def box27031_10_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram282_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram282_right : Option (Grid 12) := box27031_10_gram282_rightRows.map Grid.ofRows
private theorem box27031_10_gram282_right_eq : splitChild? row27031Orientation.signs box27031_10_gram282_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram282_right := by decide +kernel

private def box27031_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram282_left.bind (run row27031Orientation.signs 28 0x421042972197914393727431923132a073407140213093749174a2732173a07270327431a2703270a3407340713071947032a47032707340))).map Grid.toRows)
private def box27031_10_gram283_run0 : Option (Grid 12) := box27031_10_gram283_run0Rows.map Grid.ofRows
private theorem box27031_10_gram283_run0_eq : (box27031_10_gram282_left.bind (run row27031Orientation.signs 28 0x421042972197914393727431923132a073407140213093749174a2732173a07270327431a2703270a3407340713071947032a47032707340)) = box27031_10_gram283_run0 := by decide +kernel

private theorem box27031_10_gram283_run : box27031_10_gram282_left.bind (run row27031Orientation.signs 28 0x421042972197914393727431923132a073407140213093749174a2732173a07270327431a2703270a3407340713071947032a47032707340) = box27031_10_gram283_run0 :=
  box27031_10_gram283_run0_eq

def box27031_10_gram283 : Tree 12 := .close 28 0x421042972197914393727431923132a073407140213093749174a2732173a07270327431a2703270a3407340713071947032a47032707340
private theorem box27031_10_gram283_checked : box27031_10_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram282_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram283_run (by decide +kernel)

private theorem box27031_10_gram284_run : box27031_10_gram282_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram282_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram282_right

private def box27031_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram282_right 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram284_left : Option (Grid 12) := box27031_10_gram284_leftRows.map Grid.ofRows
private theorem box27031_10_gram284_left_eq : splitChild? row27031Orientation.signs box27031_10_gram282_right 0 0 0 7 (184920933208458) false = box27031_10_gram284_left := by decide +kernel

private def box27031_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram282_right 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram284_right : Option (Grid 12) := box27031_10_gram284_rightRows.map Grid.ofRows
private theorem box27031_10_gram284_right_eq : splitChild? row27031Orientation.signs box27031_10_gram282_right 0 0 0 7 (184920933208458) true = box27031_10_gram284_right := by decide +kernel

private def box27031_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram284_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340))).map Grid.toRows)
private def box27031_10_gram285_run0 : Option (Grid 12) := box27031_10_gram285_run0Rows.map Grid.ofRows
private theorem box27031_10_gram285_run0_eq : (box27031_10_gram284_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340)) = box27031_10_gram285_run0 := by decide +kernel

private theorem box27031_10_gram285_run : box27031_10_gram284_left.bind (run row27031Orientation.signs 8 0x42a0a270a4304230a072a27032707340) = box27031_10_gram285_run0 :=
  box27031_10_gram285_run0_eq

private def box27031_10_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram285_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram285_left : Option (Grid 12) := box27031_10_gram285_leftRows.map Grid.ofRows
private theorem box27031_10_gram285_left_eq : splitChild? row27031Orientation.signs box27031_10_gram285_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram285_left := by decide +kernel

private def box27031_10_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram285_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram285_right : Option (Grid 12) := box27031_10_gram285_rightRows.map Grid.ofRows
private theorem box27031_10_gram285_right_eq : splitChild? row27031Orientation.signs box27031_10_gram285_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram285_right := by decide +kernel

private def box27031_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram285_left.bind (run row27031Orientation.signs 18 0x42104297219792a4a273a3403240a42042979174213092a77194a974a470327073407140))).map Grid.toRows)
private def box27031_10_gram286_run0 : Option (Grid 12) := box27031_10_gram286_run0Rows.map Grid.ofRows
private theorem box27031_10_gram286_run0_eq : (box27031_10_gram285_left.bind (run row27031Orientation.signs 18 0x42104297219792a4a273a3403240a42042979174213092a77194a974a470327073407140)) = box27031_10_gram286_run0 := by decide +kernel

private theorem box27031_10_gram286_run : box27031_10_gram285_left.bind (run row27031Orientation.signs 18 0x42104297219792a4a273a3403240a42042979174213092a77194a974a470327073407140) = box27031_10_gram286_run0 :=
  box27031_10_gram286_run0_eq

def box27031_10_gram286 : Tree 12 := .close 18 0x42104297219792a4a273a3403240a42042979174213092a77194a974a470327073407140
private theorem box27031_10_gram286_checked : box27031_10_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram285_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram286_run (by decide +kernel)

private def box27031_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram285_right.bind (run row27031Orientation.signs 8 0x74204297923193412130917442707140))).map Grid.toRows)
private def box27031_10_gram287_run0 : Option (Grid 12) := box27031_10_gram287_run0Rows.map Grid.ofRows
private theorem box27031_10_gram287_run0_eq : (box27031_10_gram285_right.bind (run row27031Orientation.signs 8 0x74204297923193412130917442707140)) = box27031_10_gram287_run0 := by decide +kernel

private theorem box27031_10_gram287_run : box27031_10_gram285_right.bind (run row27031Orientation.signs 8 0x74204297923193412130917442707140) = box27031_10_gram287_run0 :=
  box27031_10_gram287_run0_eq

def box27031_10_gram287 : Tree 12 := .close 8 0x74204297923193412130917442707140
private theorem box27031_10_gram287_checked : box27031_10_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram285_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram287_run (by decide +kernel)

def box27031_10_gram285 : Tree 12 := .split 8 0x42a0a270a4304230a072a27032707340 4 7 (-139059443395828) box27031_10_gram286 box27031_10_gram287
private theorem box27031_10_gram285_checked : box27031_10_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram284_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram285_run box27031_10_gram285_left_eq box27031_10_gram285_right_eq box27031_10_gram286_checked box27031_10_gram287_checked

private def box27031_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram284_right.bind (run row27031Orientation.signs 31 0x40212140213042972173923142a032a0a370a270a3407340a430743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320))).map Grid.toRows)
private def box27031_10_gram288_run0 : Option (Grid 12) := box27031_10_gram288_run0Rows.map Grid.ofRows
private theorem box27031_10_gram288_run0_eq : (box27031_10_gram284_right.bind (run row27031Orientation.signs 31 0x40212140213042972173923142a032a0a370a270a3407340a430743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320)) = box27031_10_gram288_run0 := by decide +kernel

private theorem box27031_10_gram288_run : box27031_10_gram284_right.bind (run row27031Orientation.signs 31 0x40212140213042972173923142a032a0a370a270a3407340a430743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320) = box27031_10_gram288_run0 :=
  box27031_10_gram288_run0_eq

def box27031_10_gram288 : Tree 12 := .close 31 0x40212140213042972173923142a032a0a370a270a3407340a430743071302130917470a2a07232a0a270a34073407130937470a2a072a470a27073407320
private theorem box27031_10_gram288_checked : box27031_10_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram284_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram288_run (by decide +kernel)

def box27031_10_gram284 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box27031_10_gram285 box27031_10_gram288
private theorem box27031_10_gram284_checked : box27031_10_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram282_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram284_run box27031_10_gram284_left_eq box27031_10_gram284_right_eq box27031_10_gram285_checked box27031_10_gram288_checked

def box27031_10_gram282 : Tree 12 := .split 3 0xa072a2707320 4 7 (-161990188302143) box27031_10_gram283 box27031_10_gram284
private theorem box27031_10_gram282_checked : box27031_10_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram258_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram282_run box27031_10_gram282_left_eq box27031_10_gram282_right_eq box27031_10_gram283_checked box27031_10_gram284_checked

def box27031_10_gram258 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27031_10_gram259 box27031_10_gram282
private theorem box27031_10_gram258_checked : box27031_10_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram210_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram258_run box27031_10_gram258_left_eq box27031_10_gram258_right_eq box27031_10_gram259_checked box27031_10_gram282_checked

def box27031_10_gram210 : Tree 12 := .split 2 0xa4977194 0 10 (-67181168561776) box27031_10_gram211 box27031_10_gram258
theorem box27031_10_gram210_checked : box27031_10_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram209_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram210_run box27031_10_gram210_left_eq box27031_10_gram210_right_eq box27031_10_gram211_checked box27031_10_gram258_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
