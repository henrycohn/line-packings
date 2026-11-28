module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram207_run : box27686_13_gram206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram206_left

private def box27686_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram206_left 0 0 1 7 (-67047317874558) false).map Grid.toRows)
private def box27686_13_gram207_left : Option (Grid 12) := box27686_13_gram207_leftRows.map Grid.ofRows
private theorem box27686_13_gram207_left_eq : splitChild? row27686Orientation.signs box27686_13_gram206_left 0 0 1 7 (-67047317874558) false = box27686_13_gram207_left := by decide +kernel

private def box27686_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram206_left 0 0 1 7 (-67047317874558) true).map Grid.toRows)
private def box27686_13_gram207_right : Option (Grid 12) := box27686_13_gram207_rightRows.map Grid.ofRows
private theorem box27686_13_gram207_right_eq : splitChild? row27686Orientation.signs box27686_13_gram206_left 0 0 1 7 (-67047317874558) true = box27686_13_gram207_right := by decide +kernel

private theorem box27686_13_gram208_run : box27686_13_gram207_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram207_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram207_left

private def box27686_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram207_left 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram208_left : Option (Grid 12) := box27686_13_gram208_leftRows.map Grid.ofRows
private theorem box27686_13_gram208_left_eq : splitChild? row27686Orientation.signs box27686_13_gram207_left 0 0 1 10 (67047317874557) false = box27686_13_gram208_left := by decide +kernel

private def box27686_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram207_left 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram208_right : Option (Grid 12) := box27686_13_gram208_rightRows.map Grid.ofRows
private theorem box27686_13_gram208_right_eq : splitChild? row27686Orientation.signs box27686_13_gram207_left 0 0 1 10 (67047317874557) true = box27686_13_gram208_right := by decide +kernel

private def box27686_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram208_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_13_gram209_run0 : Option (Grid 12) := box27686_13_gram209_run0Rows.map Grid.ofRows
private theorem box27686_13_gram209_run0_eq : (box27686_13_gram208_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_13_gram209_run0 := by decide +kernel

private theorem box27686_13_gram209_run : box27686_13_gram208_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_13_gram209_run0 :=
  box27686_13_gram209_run0_eq

private def box27686_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram209_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram209_left : Option (Grid 12) := box27686_13_gram209_leftRows.map Grid.ofRows
private theorem box27686_13_gram209_left_eq : splitChild? row27686Orientation.signs box27686_13_gram209_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram209_left := by decide +kernel

private def box27686_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram209_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram209_right : Option (Grid 12) := box27686_13_gram209_rightRows.map Grid.ofRows
private theorem box27686_13_gram209_right_eq : splitChild? row27686Orientation.signs box27686_13_gram209_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram209_right := by decide +kernel

private def box27686_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram209_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031))).map Grid.toRows)
private def box27686_13_gram210_run0 : Option (Grid 12) := box27686_13_gram210_run0Rows.map Grid.ofRows
private theorem box27686_13_gram210_run0_eq : (box27686_13_gram209_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031)) = box27686_13_gram210_run0 := by decide +kernel

private theorem box27686_13_gram210_run : box27686_13_gram209_left.bind (run row27686Orientation.signs 6 0x84a7a387a07387a187317031) = box27686_13_gram210_run0 :=
  box27686_13_gram210_run0_eq

private def box27686_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram210_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram210_left : Option (Grid 12) := box27686_13_gram210_leftRows.map Grid.ofRows
private theorem box27686_13_gram210_left_eq : splitChild? row27686Orientation.signs box27686_13_gram210_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram210_left := by decide +kernel

private def box27686_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram210_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram210_right : Option (Grid 12) := box27686_13_gram210_rightRows.map Grid.ofRows
private theorem box27686_13_gram210_right_eq : splitChild? row27686Orientation.signs box27686_13_gram210_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram210_right := by decide +kernel

private def box27686_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram210_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341))).map Grid.toRows)
private def box27686_13_gram211_run0 : Option (Grid 12) := box27686_13_gram211_run0Rows.map Grid.ofRows
private theorem box27686_13_gram211_run0_eq : (box27686_13_gram210_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341)) = box27686_13_gram211_run0 := by decide +kernel

private theorem box27686_13_gram211_run : box27686_13_gram210_left.bind (run row27686Orientation.signs 10 0xa053a04350434381a47184715471a37143717341) = box27686_13_gram211_run0 :=
  box27686_13_gram211_run0_eq

def box27686_13_gram211 : Tree 12 := .close 10 0xa053a04350434381a47184715471a37143717341
private theorem box27686_13_gram211_checked : box27686_13_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram211_run (by decide +kernel)

private def box27686_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram210_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031))).map Grid.toRows)
private def box27686_13_gram212_run0 : Option (Grid 12) := box27686_13_gram212_run0Rows.map Grid.ofRows
private theorem box27686_13_gram212_run0_eq : (box27686_13_gram210_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031)) = box27686_13_gram212_run0 := by decide +kernel

private theorem box27686_13_gram212_run : box27686_13_gram210_right.bind (run row27686Orientation.signs 7 0x8073804343818471437173417031) = box27686_13_gram212_run0 :=
  box27686_13_gram212_run0_eq

def box27686_13_gram212 : Tree 12 := .close 7 0x8073804343818471437173417031
private theorem box27686_13_gram212_checked : box27686_13_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram212_run (by decide +kernel)

def box27686_13_gram210 : Tree 12 := .split 6 0x84a7a387a07387a187317031 1 7 (-90268420643306) box27686_13_gram211 box27686_13_gram212
private theorem box27686_13_gram210_checked : box27686_13_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram210_run box27686_13_gram210_left_eq box27686_13_gram210_right_eq box27686_13_gram211_checked box27686_13_gram212_checked

private theorem box27686_13_gram213_run : box27686_13_gram209_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram209_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram209_right

private def box27686_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram209_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram213_left : Option (Grid 12) := box27686_13_gram213_leftRows.map Grid.ofRows
private theorem box27686_13_gram213_left_eq : splitChild? row27686Orientation.signs box27686_13_gram209_right 0 0 1 7 (-90268420643306) false = box27686_13_gram213_left := by decide +kernel

private def box27686_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram209_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram213_right : Option (Grid 12) := box27686_13_gram213_rightRows.map Grid.ofRows
private theorem box27686_13_gram213_right_eq : splitChild? row27686Orientation.signs box27686_13_gram209_right 0 0 1 7 (-90268420643306) true = box27686_13_gram213_right := by decide +kernel

private def box27686_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram213_left.bind (run row27686Orientation.signs 5 0x71434371439191749731))).map Grid.toRows)
private def box27686_13_gram214_run0 : Option (Grid 12) := box27686_13_gram214_run0Rows.map Grid.ofRows
private theorem box27686_13_gram214_run0_eq : (box27686_13_gram213_left.bind (run row27686Orientation.signs 5 0x71434371439191749731)) = box27686_13_gram214_run0 := by decide +kernel

private theorem box27686_13_gram214_run : box27686_13_gram213_left.bind (run row27686Orientation.signs 5 0x71434371439191749731) = box27686_13_gram214_run0 :=
  box27686_13_gram214_run0_eq

def box27686_13_gram214 : Tree 12 := .close 5 0x71434371439191749731
private theorem box27686_13_gram214_checked : box27686_13_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram214_run (by decide +kernel)

private def box27686_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram213_right.bind (run row27686Orientation.signs 25 0x80748493807370328091409184714371734132707094917484939783987387a14391987197419174817387a1973187317031))).map Grid.toRows)
private def box27686_13_gram215_run0 : Option (Grid 12) := box27686_13_gram215_run0Rows.map Grid.ofRows
private theorem box27686_13_gram215_run0_eq : (box27686_13_gram213_right.bind (run row27686Orientation.signs 25 0x80748493807370328091409184714371734132707094917484939783987387a14391987197419174817387a1973187317031)) = box27686_13_gram215_run0 := by decide +kernel

private theorem box27686_13_gram215_run : box27686_13_gram213_right.bind (run row27686Orientation.signs 25 0x80748493807370328091409184714371734132707094917484939783987387a14391987197419174817387a1973187317031) = box27686_13_gram215_run0 :=
  box27686_13_gram215_run0_eq

def box27686_13_gram215 : Tree 12 := .close 25 0x80748493807370328091409184714371734132707094917484939783987387a14391987197419174817387a1973187317031
private theorem box27686_13_gram215_checked : box27686_13_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram215_run (by decide +kernel)

def box27686_13_gram213 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram214 box27686_13_gram215
private theorem box27686_13_gram213_checked : box27686_13_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram209_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram213_run box27686_13_gram213_left_eq box27686_13_gram213_right_eq box27686_13_gram214_checked box27686_13_gram215_checked

def box27686_13_gram209 : Tree 12 := .split 1 0xa471 3 7 (-57183195583917) box27686_13_gram210 box27686_13_gram213
private theorem box27686_13_gram209_checked : box27686_13_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram209_run box27686_13_gram209_left_eq box27686_13_gram209_right_eq box27686_13_gram210_checked box27686_13_gram213_checked

private def box27686_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram208_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_13_gram216_run0 : Option (Grid 12) := box27686_13_gram216_run0Rows.map Grid.ofRows
private theorem box27686_13_gram216_run0_eq : (box27686_13_gram208_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_13_gram216_run0 := by decide +kernel

private theorem box27686_13_gram216_run : box27686_13_gram208_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_13_gram216_run0 :=
  box27686_13_gram216_run0_eq

private def box27686_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram216_left : Option (Grid 12) := box27686_13_gram216_leftRows.map Grid.ofRows
private theorem box27686_13_gram216_left_eq : splitChild? row27686Orientation.signs box27686_13_gram216_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram216_left := by decide +kernel

private def box27686_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram216_right : Option (Grid 12) := box27686_13_gram216_rightRows.map Grid.ofRows
private theorem box27686_13_gram216_right_eq : splitChild? row27686Orientation.signs box27686_13_gram216_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram216_right := by decide +kernel

private theorem box27686_13_gram217_run : box27686_13_gram216_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram216_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram216_left

private def box27686_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram217_left : Option (Grid 12) := box27686_13_gram217_leftRows.map Grid.ofRows
private theorem box27686_13_gram217_left_eq : splitChild? row27686Orientation.signs box27686_13_gram216_left 0 0 1 7 (-90268420643306) false = box27686_13_gram217_left := by decide +kernel

private def box27686_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram217_right : Option (Grid 12) := box27686_13_gram217_rightRows.map Grid.ofRows
private theorem box27686_13_gram217_right_eq : splitChild? row27686Orientation.signs box27686_13_gram216_left 0 0 1 7 (-90268420643306) true = box27686_13_gram217_right := by decide +kernel

private def box27686_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram217_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371))).map Grid.toRows)
private def box27686_13_gram218_run0 : Option (Grid 12) := box27686_13_gram218_run0Rows.map Grid.ofRows
private theorem box27686_13_gram218_run0_eq : (box27686_13_gram217_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371)) = box27686_13_gram218_run0 := by decide +kernel

private theorem box27686_13_gram218_run : box27686_13_gram217_left.bind (run row27686Orientation.signs 5 0x754375a1547153714371) = box27686_13_gram218_run0 :=
  box27686_13_gram218_run0_eq

def box27686_13_gram218 : Tree 12 := .close 5 0x754375a1547153714371
private theorem box27686_13_gram218_checked : box27686_13_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram218_run (by decide +kernel)

private def box27686_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram217_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341))).map Grid.toRows)
private def box27686_13_gram219_run0 : Option (Grid 12) := box27686_13_gram219_run0Rows.map Grid.ofRows
private theorem box27686_13_gram219_run0_eq : (box27686_13_gram217_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341)) = box27686_13_gram219_run0 := by decide +kernel

private theorem box27686_13_gram219_run : box27686_13_gram217_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341) = box27686_13_gram219_run0 :=
  box27686_13_gram219_run0_eq

def box27686_13_gram219 : Tree 12 := .close 5 0x754375a1547143717341
private theorem box27686_13_gram219_checked : box27686_13_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram219_run (by decide +kernel)

def box27686_13_gram217 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram218 box27686_13_gram219
private theorem box27686_13_gram217_checked : box27686_13_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram217_run box27686_13_gram217_left_eq box27686_13_gram217_right_eq box27686_13_gram218_checked box27686_13_gram219_checked

private theorem box27686_13_gram220_run : box27686_13_gram216_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram216_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram216_right

private def box27686_13_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram220_left : Option (Grid 12) := box27686_13_gram220_leftRows.map Grid.ofRows
private theorem box27686_13_gram220_left_eq : splitChild? row27686Orientation.signs box27686_13_gram216_right 0 0 1 7 (-90268420643306) false = box27686_13_gram220_left := by decide +kernel

private def box27686_13_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram216_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram220_right : Option (Grid 12) := box27686_13_gram220_rightRows.map Grid.ofRows
private theorem box27686_13_gram220_right_eq : splitChild? row27686Orientation.signs box27686_13_gram216_right 0 0 1 7 (-90268420643306) true = box27686_13_gram220_right := by decide +kernel

private def box27686_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram220_left.bind (run row27686Orientation.signs 4 0x7143437143755471))).map Grid.toRows)
private def box27686_13_gram221_run0 : Option (Grid 12) := box27686_13_gram221_run0Rows.map Grid.ofRows
private theorem box27686_13_gram221_run0_eq : (box27686_13_gram220_left.bind (run row27686Orientation.signs 4 0x7143437143755471)) = box27686_13_gram221_run0 := by decide +kernel

private theorem box27686_13_gram221_run : box27686_13_gram220_left.bind (run row27686Orientation.signs 4 0x7143437143755471) = box27686_13_gram221_run0 :=
  box27686_13_gram221_run0_eq

def box27686_13_gram221 : Tree 12 := .close 4 0x7143437143755471
private theorem box27686_13_gram221_checked : box27686_13_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram221_run (by decide +kernel)

private def box27686_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram220_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371))).map Grid.toRows)
private def box27686_13_gram222_run0 : Option (Grid 12) := box27686_13_gram222_run0Rows.map Grid.ofRows
private theorem box27686_13_gram222_run0_eq : (box27686_13_gram220_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371)) = box27686_13_gram222_run0 := by decide +kernel

private theorem box27686_13_gram222_run : box27686_13_gram220_right.bind (run row27686Orientation.signs 5 0x3174437143a7a471a371) = box27686_13_gram222_run0 :=
  box27686_13_gram222_run0_eq

def box27686_13_gram222 : Tree 12 := .close 5 0x3174437143a7a471a371
private theorem box27686_13_gram222_checked : box27686_13_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram222_run (by decide +kernel)

def box27686_13_gram220 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram221 box27686_13_gram222
private theorem box27686_13_gram220_checked : box27686_13_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram220_run box27686_13_gram220_left_eq box27686_13_gram220_right_eq box27686_13_gram221_checked box27686_13_gram222_checked

def box27686_13_gram216 : Tree 12 := .split 1 0x75a1 3 7 (-57183195583917) box27686_13_gram217 box27686_13_gram220
private theorem box27686_13_gram216_checked : box27686_13_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram216_run box27686_13_gram216_left_eq box27686_13_gram216_right_eq box27686_13_gram217_checked box27686_13_gram220_checked

def box27686_13_gram208 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram209 box27686_13_gram216
private theorem box27686_13_gram208_checked : box27686_13_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram208_run box27686_13_gram208_left_eq box27686_13_gram208_right_eq box27686_13_gram209_checked box27686_13_gram216_checked

private def box27686_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram207_right.bind (run row27686Orientation.signs 5 0x21307032327070327031))).map Grid.toRows)
private def box27686_13_gram223_run0 : Option (Grid 12) := box27686_13_gram223_run0Rows.map Grid.ofRows
private theorem box27686_13_gram223_run0_eq : (box27686_13_gram207_right.bind (run row27686Orientation.signs 5 0x21307032327070327031)) = box27686_13_gram223_run0 := by decide +kernel

private theorem box27686_13_gram223_run : box27686_13_gram207_right.bind (run row27686Orientation.signs 5 0x21307032327070327031) = box27686_13_gram223_run0 :=
  box27686_13_gram223_run0_eq

private def box27686_13_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_run0 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram223_left : Option (Grid 12) := box27686_13_gram223_leftRows.map Grid.ofRows
private theorem box27686_13_gram223_left_eq : splitChild? row27686Orientation.signs box27686_13_gram223_run0 0 0 1 10 (67047317874557) false = box27686_13_gram223_left := by decide +kernel

private def box27686_13_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_run0 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram223_right : Option (Grid 12) := box27686_13_gram223_rightRows.map Grid.ofRows
private theorem box27686_13_gram223_right_eq : splitChild? row27686Orientation.signs box27686_13_gram223_run0 0 0 1 10 (67047317874557) true = box27686_13_gram223_right := by decide +kernel

private theorem box27686_13_gram224_run : box27686_13_gram223_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram223_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram223_left

private def box27686_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_left 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram224_left : Option (Grid 12) := box27686_13_gram224_leftRows.map Grid.ofRows
private theorem box27686_13_gram224_left_eq : splitChild? row27686Orientation.signs box27686_13_gram223_left 0 0 3 7 (-57183195583917) false = box27686_13_gram224_left := by decide +kernel

private def box27686_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_left 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram224_right : Option (Grid 12) := box27686_13_gram224_rightRows.map Grid.ofRows
private theorem box27686_13_gram224_right_eq : splitChild? row27686Orientation.signs box27686_13_gram223_left 0 0 3 7 (-57183195583917) true = box27686_13_gram224_right := by decide +kernel

private def box27686_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram224_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370322130321021a7a273))).map Grid.toRows)
private def box27686_13_gram225_run0 : Option (Grid 12) := box27686_13_gram225_run0Rows.map Grid.ofRows
private theorem box27686_13_gram225_run0_eq : (box27686_13_gram224_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370322130321021a7a273)) = box27686_13_gram225_run0 := by decide +kernel

private theorem box27686_13_gram225_run : box27686_13_gram224_left.bind (run row27686Orientation.signs 10 0x7321213071203210217370322130321021a7a273) = box27686_13_gram225_run0 :=
  box27686_13_gram225_run0_eq

def box27686_13_gram225 : Tree 12 := .close 10 0x7321213071203210217370322130321021a7a273
private theorem box27686_13_gram225_checked : box27686_13_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram225_run (by decide +kernel)

private def box27686_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram224_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270))).map Grid.toRows)
private def box27686_13_gram226_run0 : Option (Grid 12) := box27686_13_gram226_run0Rows.map Grid.ofRows
private theorem box27686_13_gram226_run0_eq : (box27686_13_gram224_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270)) = box27686_13_gram226_run0 := by decide +kernel

private theorem box27686_13_gram226_run : box27686_13_gram224_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270) = box27686_13_gram226_run0 :=
  box27686_13_gram226_run0_eq

def box27686_13_gram226 : Tree 12 := .close 10 0x7310713270323271703173212130321021733270
private theorem box27686_13_gram226_checked : box27686_13_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram226_run (by decide +kernel)

def box27686_13_gram224 : Tree 12 := .split 0 0x0 3 7 (-57183195583917) box27686_13_gram225 box27686_13_gram226
private theorem box27686_13_gram224_checked : box27686_13_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram224_run box27686_13_gram224_left_eq box27686_13_gram224_right_eq box27686_13_gram225_checked box27686_13_gram226_checked

private theorem box27686_13_gram227_run : box27686_13_gram223_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram223_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram223_right

private def box27686_13_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_right 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram227_left : Option (Grid 12) := box27686_13_gram227_leftRows.map Grid.ofRows
private theorem box27686_13_gram227_left_eq : splitChild? row27686Orientation.signs box27686_13_gram223_right 0 0 3 7 (-57183195583917) false = box27686_13_gram227_left := by decide +kernel

private def box27686_13_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram223_right 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram227_right : Option (Grid 12) := box27686_13_gram227_rightRows.map Grid.ofRows
private theorem box27686_13_gram227_right_eq : splitChild? row27686Orientation.signs box27686_13_gram223_right 0 0 3 7 (-57183195583917) true = box27686_13_gram227_right := by decide +kernel

private def box27686_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram227_left.bind (run row27686Orientation.signs 7 0x7321213032102173327070323270))).map Grid.toRows)
private def box27686_13_gram228_run0 : Option (Grid 12) := box27686_13_gram228_run0Rows.map Grid.ofRows
private theorem box27686_13_gram228_run0_eq : (box27686_13_gram227_left.bind (run row27686Orientation.signs 7 0x7321213032102173327070323270)) = box27686_13_gram228_run0 := by decide +kernel

private theorem box27686_13_gram228_run : box27686_13_gram227_left.bind (run row27686Orientation.signs 7 0x7321213032102173327070323270) = box27686_13_gram228_run0 :=
  box27686_13_gram228_run0_eq

def box27686_13_gram228 : Tree 12 := .close 7 0x7321213032102173327070323270
private theorem box27686_13_gram228_checked : box27686_13_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram228_run (by decide +kernel)

private def box27686_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram227_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270))).map Grid.toRows)
private def box27686_13_gram229_run0 : Option (Grid 12) := box27686_13_gram229_run0Rows.map Grid.ofRows
private theorem box27686_13_gram229_run0_eq : (box27686_13_gram227_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270)) = box27686_13_gram229_run0 := by decide +kernel

private theorem box27686_13_gram229_run : box27686_13_gram227_right.bind (run row27686Orientation.signs 10 0x7310713270323271703173212130321021733270) = box27686_13_gram229_run0 :=
  box27686_13_gram229_run0_eq

def box27686_13_gram229 : Tree 12 := .close 10 0x7310713270323271703173212130321021733270
private theorem box27686_13_gram229_checked : box27686_13_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram229_run (by decide +kernel)

def box27686_13_gram227 : Tree 12 := .split 0 0x0 3 7 (-57183195583917) box27686_13_gram228 box27686_13_gram229
private theorem box27686_13_gram227_checked : box27686_13_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram227_run box27686_13_gram227_left_eq box27686_13_gram227_right_eq box27686_13_gram228_checked box27686_13_gram229_checked

def box27686_13_gram223 : Tree 12 := .split 5 0x21307032327070327031 1 10 (67047317874557) box27686_13_gram224 box27686_13_gram227
private theorem box27686_13_gram223_checked : box27686_13_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram223_run box27686_13_gram223_left_eq box27686_13_gram223_right_eq box27686_13_gram224_checked box27686_13_gram227_checked

def box27686_13_gram207 : Tree 12 := .split 0 0x0 1 7 (-67047317874558) box27686_13_gram208 box27686_13_gram223
theorem box27686_13_gram207_checked : box27686_13_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram207_run box27686_13_gram207_left_eq box27686_13_gram207_right_eq box27686_13_gram208_checked box27686_13_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
