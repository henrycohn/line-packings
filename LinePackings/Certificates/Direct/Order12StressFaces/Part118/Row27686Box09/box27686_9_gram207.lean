module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram207_run : box27686_9_gram206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram206_left

private def box27686_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram206_left 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram207_left : Option (Grid 12) := box27686_9_gram207_leftRows.map Grid.ofRows
private theorem box27686_9_gram207_left_eq : splitChild? row27686Orientation.signs box27686_9_gram206_left 0 0 1 10 (65241769148657) false = box27686_9_gram207_left := by decide +kernel

private def box27686_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram206_left 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram207_right : Option (Grid 12) := box27686_9_gram207_rightRows.map Grid.ofRows
private theorem box27686_9_gram207_right_eq : splitChild? row27686Orientation.signs box27686_9_gram206_left 0 0 1 10 (65241769148657) true = box27686_9_gram207_right := by decide +kernel

private theorem box27686_9_gram208_run : box27686_9_gram207_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram207_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram207_left

private def box27686_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram207_left 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram208_left : Option (Grid 12) := box27686_9_gram208_leftRows.map Grid.ofRows
private theorem box27686_9_gram208_left_eq : splitChild? row27686Orientation.signs box27686_9_gram207_left 0 0 3 7 (-11003575320874) false = box27686_9_gram208_left := by decide +kernel

private def box27686_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram207_left 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram208_right : Option (Grid 12) := box27686_9_gram208_rightRows.map Grid.ofRows
private theorem box27686_9_gram208_right_eq : splitChild? row27686Orientation.signs box27686_9_gram207_left 0 0 3 7 (-11003575320874) true = box27686_9_gram208_right := by decide +kernel

private theorem box27686_9_gram209_run : box27686_9_gram208_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram208_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram208_left

private def box27686_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram208_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram209_left : Option (Grid 12) := box27686_9_gram209_leftRows.map Grid.ofRows
private theorem box27686_9_gram209_left_eq : splitChild? row27686Orientation.signs box27686_9_gram208_left 0 0 1 7 (-88640651402745) false = box27686_9_gram209_left := by decide +kernel

private def box27686_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram208_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram209_right : Option (Grid 12) := box27686_9_gram209_rightRows.map Grid.ofRows
private theorem box27686_9_gram209_right_eq : splitChild? row27686Orientation.signs box27686_9_gram208_left 0 0 1 7 (-88640651402745) true = box27686_9_gram209_right := by decide +kernel

private def box27686_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram209_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_9_gram210_run0 : Option (Grid 12) := box27686_9_gram210_run0Rows.map Grid.ofRows
private theorem box27686_9_gram210_run0_eq : (box27686_9_gram209_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram210_run0 := by decide +kernel

private theorem box27686_9_gram210_run : box27686_9_gram209_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram210_run0 :=
  box27686_9_gram210_run0_eq

private def box27686_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram210_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram210_left : Option (Grid 12) := box27686_9_gram210_leftRows.map Grid.ofRows
private theorem box27686_9_gram210_left_eq : splitChild? row27686Orientation.signs box27686_9_gram210_run0 0 0 1 10 (41842886894570) false = box27686_9_gram210_left := by decide +kernel

private def box27686_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram210_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram210_right : Option (Grid 12) := box27686_9_gram210_rightRows.map Grid.ofRows
private theorem box27686_9_gram210_right_eq : splitChild? row27686Orientation.signs box27686_9_gram210_run0 0 0 1 10 (41842886894570) true = box27686_9_gram210_right := by decide +kernel

private def box27686_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram210_left.bind (run row27686Orientation.signs 17 0x8490984090848493807387a184a143a143818471983084a7a3878173807387a1a471))).map Grid.toRows)
private def box27686_9_gram211_run0 : Option (Grid 12) := box27686_9_gram211_run0Rows.map Grid.ofRows
private theorem box27686_9_gram211_run0_eq : (box27686_9_gram210_left.bind (run row27686Orientation.signs 17 0x8490984090848493807387a184a143a143818471983084a7a3878173807387a1a471)) = box27686_9_gram211_run0 := by decide +kernel

private theorem box27686_9_gram211_run : box27686_9_gram210_left.bind (run row27686Orientation.signs 17 0x8490984090848493807387a184a143a143818471983084a7a3878173807387a1a471) = box27686_9_gram211_run0 :=
  box27686_9_gram211_run0_eq

def box27686_9_gram211 : Tree 12 := .close 17 0x8490984090848493807387a184a143a143818471983084a7a3878173807387a1a471
private theorem box27686_9_gram211_checked : box27686_9_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram211_run (by decide +kernel)

private def box27686_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram210_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram212_run0 : Option (Grid 12) := box27686_9_gram212_run0Rows.map Grid.ofRows
private theorem box27686_9_gram212_run0_eq : (box27686_9_gram210_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_9_gram212_run0 := by decide +kernel

private theorem box27686_9_gram212_run : box27686_9_gram210_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_9_gram212_run0 :=
  box27686_9_gram212_run0_eq

def box27686_9_gram212 : Tree 12 := .close 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_9_gram212_checked : box27686_9_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram212_run (by decide +kernel)

def box27686_9_gram210 : Tree 12 := .split 1 0x7031 1 10 (41842886894570) box27686_9_gram211 box27686_9_gram212
private theorem box27686_9_gram210_checked : box27686_9_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram209_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram210_run box27686_9_gram210_left_eq box27686_9_gram210_right_eq box27686_9_gram211_checked box27686_9_gram212_checked

private def box27686_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram209_right.bind (run row27686Orientation.signs 16 0x8174849387a143719840807343819871847184a79174817387a1a47197317031))).map Grid.toRows)
private def box27686_9_gram213_run0 : Option (Grid 12) := box27686_9_gram213_run0Rows.map Grid.ofRows
private theorem box27686_9_gram213_run0_eq : (box27686_9_gram209_right.bind (run row27686Orientation.signs 16 0x8174849387a143719840807343819871847184a79174817387a1a47197317031)) = box27686_9_gram213_run0 := by decide +kernel

private theorem box27686_9_gram213_run : box27686_9_gram209_right.bind (run row27686Orientation.signs 16 0x8174849387a143719840807343819871847184a79174817387a1a47197317031) = box27686_9_gram213_run0 :=
  box27686_9_gram213_run0_eq

def box27686_9_gram213 : Tree 12 := .close 16 0x8174849387a143719840807343819871847184a79174817387a1a47197317031
private theorem box27686_9_gram213_checked : box27686_9_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram209_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram213_run (by decide +kernel)

def box27686_9_gram209 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram210 box27686_9_gram213
private theorem box27686_9_gram209_checked : box27686_9_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram209_run box27686_9_gram209_left_eq box27686_9_gram209_right_eq box27686_9_gram210_checked box27686_9_gram213_checked

private theorem box27686_9_gram214_run : box27686_9_gram208_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram208_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram208_right

private def box27686_9_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram208_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram214_left : Option (Grid 12) := box27686_9_gram214_leftRows.map Grid.ofRows
private theorem box27686_9_gram214_left_eq : splitChild? row27686Orientation.signs box27686_9_gram208_right 0 0 1 7 (-88640651402745) false = box27686_9_gram214_left := by decide +kernel

private def box27686_9_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram208_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram214_right : Option (Grid 12) := box27686_9_gram214_rightRows.map Grid.ofRows
private theorem box27686_9_gram214_right_eq : splitChild? row27686Orientation.signs box27686_9_gram208_right 0 0 1 7 (-88640651402745) true = box27686_9_gram214_right := by decide +kernel

private def box27686_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram214_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_9_gram215_run0 : Option (Grid 12) := box27686_9_gram215_run0Rows.map Grid.ofRows
private theorem box27686_9_gram215_run0_eq : (box27686_9_gram214_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_9_gram215_run0 := by decide +kernel

private theorem box27686_9_gram215_run : box27686_9_gram214_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_9_gram215_run0 :=
  box27686_9_gram215_run0_eq

private def box27686_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram215_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram215_left : Option (Grid 12) := box27686_9_gram215_leftRows.map Grid.ofRows
private theorem box27686_9_gram215_left_eq : splitChild? row27686Orientation.signs box27686_9_gram215_run0 0 0 1 10 (41842886894570) false = box27686_9_gram215_left := by decide +kernel

private def box27686_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram215_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram215_right : Option (Grid 12) := box27686_9_gram215_rightRows.map Grid.ofRows
private theorem box27686_9_gram215_right_eq : splitChild? row27686Orientation.signs box27686_9_gram215_run0 0 0 1 10 (41842886894570) true = box27686_9_gram215_right := by decide +kernel

private def box27686_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram215_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_9_gram216_run0 : Option (Grid 12) := box27686_9_gram216_run0Rows.map Grid.ofRows
private theorem box27686_9_gram216_run0_eq : (box27686_9_gram215_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_9_gram216_run0 := by decide +kernel

private theorem box27686_9_gram216_run : box27686_9_gram215_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_9_gram216_run0 :=
  box27686_9_gram216_run0_eq

def box27686_9_gram216 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_9_gram216_checked : box27686_9_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram216_run (by decide +kernel)

private def box27686_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram215_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram217_run0 : Option (Grid 12) := box27686_9_gram217_run0Rows.map Grid.ofRows
private theorem box27686_9_gram217_run0_eq : (box27686_9_gram215_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_9_gram217_run0 := by decide +kernel

private theorem box27686_9_gram217_run : box27686_9_gram215_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_9_gram217_run0 :=
  box27686_9_gram217_run0_eq

def box27686_9_gram217 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_9_gram217_checked : box27686_9_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram215_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram217_run (by decide +kernel)

def box27686_9_gram215 : Tree 12 := .split 2 0x84717031 1 10 (41842886894570) box27686_9_gram216 box27686_9_gram217
private theorem box27686_9_gram215_checked : box27686_9_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram215_run box27686_9_gram215_left_eq box27686_9_gram215_right_eq box27686_9_gram216_checked box27686_9_gram217_checked

private def box27686_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram214_right.bind (run row27686Orientation.signs 18 0x8741849081909810809491749783807387a184719840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_9_gram218_run0 : Option (Grid 12) := box27686_9_gram218_run0Rows.map Grid.ofRows
private theorem box27686_9_gram218_run0_eq : (box27686_9_gram214_right.bind (run row27686Orientation.signs 18 0x8741849081909810809491749783807387a184719840983084a78173807387a1a4718471)) = box27686_9_gram218_run0 := by decide +kernel

private theorem box27686_9_gram218_run : box27686_9_gram214_right.bind (run row27686Orientation.signs 18 0x8741849081909810809491749783807387a184719840983084a78173807387a1a4718471) = box27686_9_gram218_run0 :=
  box27686_9_gram218_run0_eq

def box27686_9_gram218 : Tree 12 := .close 18 0x8741849081909810809491749783807387a184719840983084a78173807387a1a4718471
private theorem box27686_9_gram218_checked : box27686_9_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram218_run (by decide +kernel)

def box27686_9_gram214 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram215 box27686_9_gram218
private theorem box27686_9_gram214_checked : box27686_9_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram214_run box27686_9_gram214_left_eq box27686_9_gram214_right_eq box27686_9_gram215_checked box27686_9_gram218_checked

def box27686_9_gram208 : Tree 12 := .split 0 0x0 3 7 (-11003575320874) box27686_9_gram209 box27686_9_gram214
private theorem box27686_9_gram208_checked : box27686_9_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram208_run box27686_9_gram208_left_eq box27686_9_gram208_right_eq box27686_9_gram209_checked box27686_9_gram214_checked

private def box27686_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram207_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_9_gram219_run0 : Option (Grid 12) := box27686_9_gram219_run0Rows.map Grid.ofRows
private theorem box27686_9_gram219_run0_eq : (box27686_9_gram207_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram219_run0 := by decide +kernel

private theorem box27686_9_gram219_run : box27686_9_gram207_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram219_run0 :=
  box27686_9_gram219_run0_eq

private def box27686_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram219_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
private def box27686_9_gram219_left : Option (Grid 12) := box27686_9_gram219_leftRows.map Grid.ofRows
private theorem box27686_9_gram219_left_eq : splitChild? row27686Orientation.signs box27686_9_gram219_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram219_left := by decide +kernel

private def box27686_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram219_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
private def box27686_9_gram219_right : Option (Grid 12) := box27686_9_gram219_rightRows.map Grid.ofRows
private theorem box27686_9_gram219_right_eq : splitChild? row27686Orientation.signs box27686_9_gram219_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram219_right := by decide +kernel

private def box27686_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram219_left.bind (run row27686Orientation.signs 6 0x703232702130703270313270))).map Grid.toRows)
private def box27686_9_gram220_run0 : Option (Grid 12) := box27686_9_gram220_run0Rows.map Grid.ofRows
private theorem box27686_9_gram220_run0_eq : (box27686_9_gram219_left.bind (run row27686Orientation.signs 6 0x703232702130703270313270)) = box27686_9_gram220_run0 := by decide +kernel

private theorem box27686_9_gram220_run : box27686_9_gram219_left.bind (run row27686Orientation.signs 6 0x703232702130703270313270) = box27686_9_gram220_run0 :=
  box27686_9_gram220_run0_eq

private def box27686_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram220_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram220_left : Option (Grid 12) := box27686_9_gram220_leftRows.map Grid.ofRows
private theorem box27686_9_gram220_left_eq : splitChild? row27686Orientation.signs box27686_9_gram220_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram220_left := by decide +kernel

private def box27686_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram220_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram220_right : Option (Grid 12) := box27686_9_gram220_rightRows.map Grid.ofRows
private theorem box27686_9_gram220_right_eq : splitChild? row27686Orientation.signs box27686_9_gram220_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram220_right := by decide +kernel

private def box27686_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram220_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031))).map Grid.toRows)
private def box27686_9_gram221_run0 : Option (Grid 12) := box27686_9_gram221_run0Rows.map Grid.ofRows
private theorem box27686_9_gram221_run0_eq : (box27686_9_gram220_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031)) = box27686_9_gram221_run0 := by decide +kernel

private theorem box27686_9_gram221_run : box27686_9_gram220_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a375a15471a3717031) = box27686_9_gram221_run0 :=
  box27686_9_gram221_run0_eq

private def box27686_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram221_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram221_left : Option (Grid 12) := box27686_9_gram221_leftRows.map Grid.ofRows
private theorem box27686_9_gram221_left_eq : splitChild? row27686Orientation.signs box27686_9_gram221_run0 0 0 1 10 (88640651402743) false = box27686_9_gram221_left := by decide +kernel

private def box27686_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram221_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram221_right : Option (Grid 12) := box27686_9_gram221_rightRows.map Grid.ofRows
private theorem box27686_9_gram221_right_eq : splitChild? row27686Orientation.signs box27686_9_gram221_run0 0 0 1 10 (88640651402743) true = box27686_9_gram221_right := by decide +kernel

private def box27686_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram221_left.bind (run row27686Orientation.signs 4 0x81748493987187a1))).map Grid.toRows)
private def box27686_9_gram222_run0 : Option (Grid 12) := box27686_9_gram222_run0Rows.map Grid.ofRows
private theorem box27686_9_gram222_run0_eq : (box27686_9_gram221_left.bind (run row27686Orientation.signs 4 0x81748493987187a1)) = box27686_9_gram222_run0 := by decide +kernel

private theorem box27686_9_gram222_run : box27686_9_gram221_left.bind (run row27686Orientation.signs 4 0x81748493987187a1) = box27686_9_gram222_run0 :=
  box27686_9_gram222_run0_eq

def box27686_9_gram222 : Tree 12 := .close 4 0x81748493987187a1
private theorem box27686_9_gram222_checked : box27686_9_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram222_run (by decide +kernel)

private def box27686_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram221_right.bind (run row27686Orientation.signs 8 0x71a8817487938493987187a187a3a371))).map Grid.toRows)
private def box27686_9_gram223_run0 : Option (Grid 12) := box27686_9_gram223_run0Rows.map Grid.ofRows
private theorem box27686_9_gram223_run0_eq : (box27686_9_gram221_right.bind (run row27686Orientation.signs 8 0x71a8817487938493987187a187a3a371)) = box27686_9_gram223_run0 := by decide +kernel

private theorem box27686_9_gram223_run : box27686_9_gram221_right.bind (run row27686Orientation.signs 8 0x71a8817487938493987187a187a3a371) = box27686_9_gram223_run0 :=
  box27686_9_gram223_run0_eq

def box27686_9_gram223 : Tree 12 := .close 8 0x71a8817487938493987187a187a3a371
private theorem box27686_9_gram223_checked : box27686_9_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram223_run (by decide +kernel)

def box27686_9_gram221 : Tree 12 := .split 12 0x974097419140403191434371437587a375a15471a3717031 1 10 (88640651402743) box27686_9_gram222 box27686_9_gram223
private theorem box27686_9_gram221_checked : box27686_9_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram220_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram221_run box27686_9_gram221_left_eq box27686_9_gram221_right_eq box27686_9_gram222_checked box27686_9_gram223_checked

private def box27686_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram220_right.bind (run row27686Orientation.signs 32 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1974191402130321081732173807387a140312130321081732173914387a143712130321043758173217387a15471537132702130321087a3217375a1a3717031))).map Grid.toRows)
private def box27686_9_gram224_run0 : Option (Grid 12) := box27686_9_gram224_run0Rows.map Grid.ofRows
private theorem box27686_9_gram224_run0_eq : (box27686_9_gram220_right.bind (run row27686Orientation.signs 32 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1974191402130321081732173807387a140312130321081732173914387a143712130321043758173217387a15471537132702130321087a3217375a1a3717031)) = box27686_9_gram224_run0 := by decide +kernel

private def box27686_9_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram224_run0.bind (run row27686Orientation.signs 32 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1))).map Grid.toRows)
private def box27686_9_gram224_run32 : Option (Grid 12) := box27686_9_gram224_run32Rows.map Grid.ofRows
private theorem box27686_9_gram224_run32_eq : (box27686_9_gram224_run0.bind (run row27686Orientation.signs 32 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1)) = box27686_9_gram224_run32 := by decide +kernel

private def box27686_9_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram224_run32.bind (run row27686Orientation.signs 7 0x9174978381738073703287a18471))).map Grid.toRows)
private def box27686_9_gram224_run64 : Option (Grid 12) := box27686_9_gram224_run64Rows.map Grid.ofRows
private theorem box27686_9_gram224_run64_eq : (box27686_9_gram224_run32.bind (run row27686Orientation.signs 7 0x9174978381738073703287a18471)) = box27686_9_gram224_run64 := by decide +kernel

private theorem box27686_9_gram224_run : box27686_9_gram220_right.bind (run row27686Orientation.signs 71 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1974191402130321081732173807387a140312130321081732173914387a143712130321043758173217387a15471537132702130321087a3217375a1a3717031) = box27686_9_gram224_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1974191402130321081732173807387a140312130321081732173914387a143712130321043758173217387a15471537132702130321087a3217375a1a3717031 box27686_9_gram224_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1 box27686_9_gram224_run32_eq (box27686_9_gram224_run64_eq))

private def box27686_9_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram224_run64 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram224_left : Option (Grid 12) := box27686_9_gram224_leftRows.map Grid.ofRows
private theorem box27686_9_gram224_left_eq : splitChild? row27686Orientation.signs box27686_9_gram224_run64 0 0 1 10 (88640651402743) false = box27686_9_gram224_left := by decide +kernel

private def box27686_9_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram224_run64 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram224_right : Option (Grid 12) := box27686_9_gram224_rightRows.map Grid.ofRows
private theorem box27686_9_gram224_right_eq : splitChild? row27686Orientation.signs box27686_9_gram224_run64 0 0 1 10 (88640651402743) true = box27686_9_gram224_right := by decide +kernel

private def box27686_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram224_left.bind (run row27686Orientation.signs 4 0xa1877184817487a1))).map Grid.toRows)
private def box27686_9_gram225_run0 : Option (Grid 12) := box27686_9_gram225_run0Rows.map Grid.ofRows
private theorem box27686_9_gram225_run0_eq : (box27686_9_gram224_left.bind (run row27686Orientation.signs 4 0xa1877184817487a1)) = box27686_9_gram225_run0 := by decide +kernel

private theorem box27686_9_gram225_run : box27686_9_gram224_left.bind (run row27686Orientation.signs 4 0xa1877184817487a1) = box27686_9_gram225_run0 :=
  box27686_9_gram225_run0_eq

def box27686_9_gram225 : Tree 12 := .close 4 0xa1877184817487a1
private theorem box27686_9_gram225_checked : box27686_9_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram225_run (by decide +kernel)

private def box27686_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram224_right.bind (run row27686Orientation.signs 32 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a18091847187416321984091402130b3989174978390839873527381738073703287a180918471537197418741914032109174978390838173217387a175a18091874198403210))).map Grid.toRows)
private def box27686_9_gram226_run0 : Option (Grid 12) := box27686_9_gram226_run0Rows.map Grid.ofRows
private theorem box27686_9_gram226_run0_eq : (box27686_9_gram224_right.bind (run row27686Orientation.signs 32 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a18091847187416321984091402130b3989174978390839873527381738073703287a180918471537197418741914032109174978390838173217387a175a18091874198403210)) = box27686_9_gram226_run0 := by decide +kernel

private def box27686_9_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram226_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a1809184718741))).map Grid.toRows)
private def box27686_9_gram226_run32 : Option (Grid 12) := box27686_9_gram226_run32Rows.map Grid.ofRows
private theorem box27686_9_gram226_run32_eq : (box27686_9_gram226_run0.bind (run row27686Orientation.signs 32 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a1809184718741)) = box27686_9_gram226_run32 := by decide +kernel

private def box27686_9_gram226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram226_run32.bind (run row27686Orientation.signs 17 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b2657184))).map Grid.toRows)
private def box27686_9_gram226_run64 : Option (Grid 12) := box27686_9_gram226_run64Rows.map Grid.ofRows
private theorem box27686_9_gram226_run64_eq : (box27686_9_gram226_run32.bind (run row27686Orientation.signs 17 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b2657184)) = box27686_9_gram226_run64 := by decide +kernel

private theorem box27686_9_gram226_run : box27686_9_gram224_right.bind (run row27686Orientation.signs 81 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a18091847187416321984091402130b3989174978390839873527381738073703287a180918471537197418741914032109174978390838173217387a175a18091874198403210) = box27686_9_gram226_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a18091847187416321984091402130b3989174978390839873527381738073703287a180918471537197418741914032109174978390838173217387a175a18091874198403210 box27686_9_gram226_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a1809184718741 box27686_9_gram226_run32_eq (box27686_9_gram226_run64_eq))

def box27686_9_gram226 : Tree 12 := .close 81 0xb273b763b753b35263527632b532753275a15371321063b996b8b39852b6b26571848493b573b27352732173765387a175a1b7818471537143718741862198406320b398b198b79471849174b19397838273817380736072615287a18091847187416321984091402130b3989174978390839873527381738073703287a180918471537197418741914032109174978390838173217387a175a18091874198403210
private theorem box27686_9_gram226_checked : box27686_9_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram226_run (by decide +kernel)

def box27686_9_gram224 : Tree 12 := .split 71 0x9174978381738073703287a184718741817387a184718741817387a1847187418041817387a1847187418493817387419840849387a1987184718173843287a142312130321082738173217387a1974191402130321081732173807387a140312130321081732173914387a143712130321043758173217387a15471537132702130321087a3217375a1a3717031 1 10 (88640651402743) box27686_9_gram225 box27686_9_gram226
private theorem box27686_9_gram224_checked : box27686_9_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram224_run box27686_9_gram224_left_eq box27686_9_gram224_right_eq box27686_9_gram225_checked box27686_9_gram226_checked

def box27686_9_gram220 : Tree 12 := .split 6 0x703232702130703270313270 1 7 (-88640651402745) box27686_9_gram221 box27686_9_gram224
private theorem box27686_9_gram220_checked : box27686_9_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram220_run box27686_9_gram220_left_eq box27686_9_gram220_right_eq box27686_9_gram221_checked box27686_9_gram224_checked

private theorem box27686_9_gram227_run : box27686_9_gram219_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram219_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram219_right

private def box27686_9_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram219_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram227_left : Option (Grid 12) := box27686_9_gram227_leftRows.map Grid.ofRows
private theorem box27686_9_gram227_left_eq : splitChild? row27686Orientation.signs box27686_9_gram219_right 0 0 1 7 (-88640651402745) false = box27686_9_gram227_left := by decide +kernel

private def box27686_9_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram219_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram227_right : Option (Grid 12) := box27686_9_gram227_rightRows.map Grid.ofRows
private theorem box27686_9_gram227_right_eq : splitChild? row27686Orientation.signs box27686_9_gram219_right 0 0 1 7 (-88640651402745) true = box27686_9_gram227_right := by decide +kernel

private def box27686_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram227_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031))).map Grid.toRows)
private def box27686_9_gram228_run0 : Option (Grid 12) := box27686_9_gram228_run0Rows.map Grid.ofRows
private theorem box27686_9_gram228_run0_eq : (box27686_9_gram227_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031)) = box27686_9_gram228_run0 := by decide +kernel

private theorem box27686_9_gram228_run : box27686_9_gram227_left.bind (run row27686Orientation.signs 8 0x4031849391434371437575a154717031) = box27686_9_gram228_run0 :=
  box27686_9_gram228_run0_eq

private def box27686_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram228_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram228_left : Option (Grid 12) := box27686_9_gram228_leftRows.map Grid.ofRows
private theorem box27686_9_gram228_left_eq : splitChild? row27686Orientation.signs box27686_9_gram228_run0 0 0 1 10 (88640651402743) false = box27686_9_gram228_left := by decide +kernel

private def box27686_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram228_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram228_right : Option (Grid 12) := box27686_9_gram228_rightRows.map Grid.ofRows
private theorem box27686_9_gram228_right_eq : splitChild? row27686Orientation.signs box27686_9_gram228_run0 0 0 1 10 (88640651402743) true = box27686_9_gram228_right := by decide +kernel

private def box27686_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram228_left.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_9_gram229_run0 : Option (Grid 12) := box27686_9_gram229_run0Rows.map Grid.ofRows
private theorem box27686_9_gram229_run0_eq : (box27686_9_gram228_left.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a187a3a471a371)) = box27686_9_gram229_run0 := by decide +kernel

private theorem box27686_9_gram229_run : box27686_9_gram228_left.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a187a3a471a371) = box27686_9_gram229_run0 :=
  box27686_9_gram229_run0_eq

def box27686_9_gram229 : Tree 12 := .close 11 0x87a187418490984084a78173807387a187a3a471a371
private theorem box27686_9_gram229_checked : box27686_9_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram228_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram229_run (by decide +kernel)

private def box27686_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram228_right.bind (run row27686Orientation.signs 14 0x8174849387a1439181909810917497839810807387a187a3a341a471))).map Grid.toRows)
private def box27686_9_gram230_run0 : Option (Grid 12) := box27686_9_gram230_run0Rows.map Grid.ofRows
private theorem box27686_9_gram230_run0_eq : (box27686_9_gram228_right.bind (run row27686Orientation.signs 14 0x8174849387a1439181909810917497839810807387a187a3a341a471)) = box27686_9_gram230_run0 := by decide +kernel

private theorem box27686_9_gram230_run : box27686_9_gram228_right.bind (run row27686Orientation.signs 14 0x8174849387a1439181909810917497839810807387a187a3a341a471) = box27686_9_gram230_run0 :=
  box27686_9_gram230_run0_eq

def box27686_9_gram230 : Tree 12 := .close 14 0x8174849387a1439181909810917497839810807387a187a3a341a471
private theorem box27686_9_gram230_checked : box27686_9_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram228_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram230_run (by decide +kernel)

def box27686_9_gram228 : Tree 12 := .split 8 0x4031849391434371437575a154717031 1 10 (88640651402743) box27686_9_gram229 box27686_9_gram230
private theorem box27686_9_gram228_checked : box27686_9_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram227_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram228_run box27686_9_gram228_left_eq box27686_9_gram228_right_eq box27686_9_gram229_checked box27686_9_gram230_checked

private def box27686_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram227_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_9_gram231_run0 : Option (Grid 12) := box27686_9_gram231_run0Rows.map Grid.ofRows
private theorem box27686_9_gram231_run0_eq : (box27686_9_gram227_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_9_gram231_run0 := by decide +kernel

private theorem box27686_9_gram231_run : box27686_9_gram227_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_9_gram231_run0 :=
  box27686_9_gram231_run0_eq

private def box27686_9_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram231_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram231_left : Option (Grid 12) := box27686_9_gram231_leftRows.map Grid.ofRows
private theorem box27686_9_gram231_left_eq : splitChild? row27686Orientation.signs box27686_9_gram231_run0 0 0 1 10 (88640651402743) false = box27686_9_gram231_left := by decide +kernel

private def box27686_9_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram231_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram231_right : Option (Grid 12) := box27686_9_gram231_rightRows.map Grid.ofRows
private theorem box27686_9_gram231_right_eq : splitChild? row27686Orientation.signs box27686_9_gram231_run0 0 0 1 10 (88640651402743) true = box27686_9_gram231_right := by decide +kernel

private def box27686_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram231_left.bind (run row27686Orientation.signs 26 0xa1877184817487a187418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram232_run0 : Option (Grid 12) := box27686_9_gram232_run0Rows.map Grid.ofRows
private theorem box27686_9_gram232_run0_eq : (box27686_9_gram231_left.bind (run row27686Orientation.signs 26 0xa1877184817487a187418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471)) = box27686_9_gram232_run0 := by decide +kernel

private theorem box27686_9_gram232_run : box27686_9_gram231_left.bind (run row27686Orientation.signs 26 0xa1877184817487a187418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471) = box27686_9_gram232_run0 :=
  box27686_9_gram232_run0_eq

def box27686_9_gram232 : Tree 12 := .close 26 0xa1877184817487a187418490984080948493817380739853954387a184a1857153714371954184a74375817387a175a154a1a471
private theorem box27686_9_gram232_checked : box27686_9_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram231_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram232_run (by decide +kernel)

private def box27686_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram231_right.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1984091402130321084938173217387a18471974140312130981032108473817321738073914387a1537143712130321043758173217387a175a154a1a4712130))).map Grid.toRows)
private def box27686_9_gram233_run0 : Option (Grid 12) := box27686_9_gram233_run0Rows.map Grid.ofRows
private theorem box27686_9_gram233_run0_eq : (box27686_9_gram231_right.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1984091402130321084938173217387a18471974140312130981032108473817321738073914387a1537143712130321043758173217387a175a154a1a4712130)) = box27686_9_gram233_run0 := by decide +kernel

private def box27686_9_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram233_run0.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1))).map Grid.toRows)
private def box27686_9_gram233_run32 : Option (Grid 12) := box27686_9_gram233_run32Rows.map Grid.ofRows
private theorem box27686_9_gram233_run32_eq : (box27686_9_gram233_run0.bind (run row27686Orientation.signs 32 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1)) = box27686_9_gram233_run32 := by decide +kernel

private def box27686_9_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram233_run32.bind (run row27686Orientation.signs 24 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b184917484939783))).map Grid.toRows)
private def box27686_9_gram233_run64 : Option (Grid 12) := box27686_9_gram233_run64Rows.map Grid.ofRows
private theorem box27686_9_gram233_run64_eq : (box27686_9_gram233_run32.bind (run row27686Orientation.signs 24 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b184917484939783)) = box27686_9_gram233_run64 := by decide +kernel

private theorem box27686_9_gram233_run : box27686_9_gram231_right.bind (run row27686Orientation.signs 88 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1984091402130321084938173217387a18471974140312130981032108473817321738073914387a1537143712130321043758173217387a175a154a1a4712130) = box27686_9_gram233_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1984091402130321084938173217387a18471974140312130981032108473817321738073914387a1537143712130321043758173217387a175a154a1a4712130 box27686_9_gram233_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1 box27686_9_gram233_run32_eq (box27686_9_gram233_run64_eq))

def box27686_9_gram233 : Tree 12 := .close 88 0x52b6b2848493b573b2738273527387a14391b781b48142818471874182303210b398b1984287b794b18491748493978398738173217387a1439180918741973182302130321091748493b193978391738173217387a143918091874121303210b39891748493978382738173217387a1984091402130321084938173217387a18471974140312130981032108473817321738073914387a1537143712130321043758173217387a175a154a1a4712130
private theorem box27686_9_gram233_checked : box27686_9_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram231_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram233_run (by decide +kernel)

def box27686_9_gram231 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (88640651402743) box27686_9_gram232 box27686_9_gram233
private theorem box27686_9_gram231_checked : box27686_9_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram227_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram231_run box27686_9_gram231_left_eq box27686_9_gram231_right_eq box27686_9_gram232_checked box27686_9_gram233_checked

def box27686_9_gram227 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram228 box27686_9_gram231
private theorem box27686_9_gram227_checked : box27686_9_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram227_run box27686_9_gram227_left_eq box27686_9_gram227_right_eq box27686_9_gram228_checked box27686_9_gram231_checked

def box27686_9_gram219 : Tree 12 := .split 1 0x75a1 3 7 (-11003575320874) box27686_9_gram220 box27686_9_gram227
private theorem box27686_9_gram219_checked : box27686_9_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram219_run box27686_9_gram219_left_eq box27686_9_gram219_right_eq box27686_9_gram220_checked box27686_9_gram227_checked

def box27686_9_gram207 : Tree 12 := .split 0 0x0 1 10 (65241769148657) box27686_9_gram208 box27686_9_gram219
theorem box27686_9_gram207_checked : box27686_9_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram207_run box27686_9_gram207_left_eq box27686_9_gram207_right_eq box27686_9_gram208_checked box27686_9_gram219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
