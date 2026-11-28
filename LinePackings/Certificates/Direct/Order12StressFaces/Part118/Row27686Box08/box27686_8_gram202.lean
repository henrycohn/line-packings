module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram184_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_8_gram202_run0 : Option (Grid 12) := box27686_8_gram202_run0Rows.map Grid.ofRows
private theorem box27686_8_gram202_run0_eq : (box27686_8_gram184_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_8_gram202_run0 := by decide +kernel

private theorem box27686_8_gram202_run : box27686_8_gram184_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_8_gram202_run0 :=
  box27686_8_gram202_run0_eq

private def box27686_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram202_run0 0 0 1 7 (-64791291125861) false).map Grid.toRows)
private def box27686_8_gram202_left : Option (Grid 12) := box27686_8_gram202_leftRows.map Grid.ofRows
private theorem box27686_8_gram202_left_eq : splitChild? row27686Orientation.signs box27686_8_gram202_run0 0 0 1 7 (-64791291125861) false = box27686_8_gram202_left := by decide +kernel

private def box27686_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram202_run0 0 0 1 7 (-64791291125861) true).map Grid.toRows)
private def box27686_8_gram202_right : Option (Grid 12) := box27686_8_gram202_rightRows.map Grid.ofRows
private theorem box27686_8_gram202_right_eq : splitChild? row27686Orientation.signs box27686_8_gram202_run0 0 0 1 7 (-64791291125861) true = box27686_8_gram202_right := by decide +kernel

private theorem box27686_8_gram203_run : box27686_8_gram202_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram202_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram202_left

private def box27686_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram202_left 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram203_left : Option (Grid 12) := box27686_8_gram203_leftRows.map Grid.ofRows
private theorem box27686_8_gram203_left_eq : splitChild? row27686Orientation.signs box27686_8_gram202_left 0 0 1 10 (64791291125860) false = box27686_8_gram203_left := by decide +kernel

private def box27686_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram202_left 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram203_right : Option (Grid 12) := box27686_8_gram203_rightRows.map Grid.ofRows
private theorem box27686_8_gram203_right_eq : splitChild? row27686Orientation.signs box27686_8_gram202_left 0 0 1 10 (64791291125860) true = box27686_8_gram203_right := by decide +kernel

private theorem box27686_8_gram204_run : box27686_8_gram203_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram203_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram203_left

private def box27686_8_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram203_left 0 0 3 7 (-11435552781389) false).map Grid.toRows)
private def box27686_8_gram204_left : Option (Grid 12) := box27686_8_gram204_leftRows.map Grid.ofRows
private theorem box27686_8_gram204_left_eq : splitChild? row27686Orientation.signs box27686_8_gram203_left 0 0 3 7 (-11435552781389) false = box27686_8_gram204_left := by decide +kernel

private def box27686_8_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram203_left 0 0 3 7 (-11435552781389) true).map Grid.toRows)
private def box27686_8_gram204_right : Option (Grid 12) := box27686_8_gram204_rightRows.map Grid.ofRows
private theorem box27686_8_gram204_right_eq : splitChild? row27686Orientation.signs box27686_8_gram203_left 0 0 3 7 (-11435552781389) true = box27686_8_gram204_right := by decide +kernel

private theorem box27686_8_gram205_run : box27686_8_gram204_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram204_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram204_left

private def box27686_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram204_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram205_left : Option (Grid 12) := box27686_8_gram205_leftRows.map Grid.ofRows
private theorem box27686_8_gram205_left_eq : splitChild? row27686Orientation.signs box27686_8_gram204_left 0 0 1 7 (-88234466724836) false = box27686_8_gram205_left := by decide +kernel

private def box27686_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram204_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram205_right : Option (Grid 12) := box27686_8_gram205_rightRows.map Grid.ofRows
private theorem box27686_8_gram205_right_eq : splitChild? row27686Orientation.signs box27686_8_gram204_left 0 0 1 7 (-88234466724836) true = box27686_8_gram205_right := by decide +kernel

private def box27686_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram205_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_8_gram206_run0 : Option (Grid 12) := box27686_8_gram206_run0Rows.map Grid.ofRows
private theorem box27686_8_gram206_run0_eq : (box27686_8_gram205_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_8_gram206_run0 := by decide +kernel

private theorem box27686_8_gram206_run : box27686_8_gram205_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_8_gram206_run0 :=
  box27686_8_gram206_run0_eq

private def box27686_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram206_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram206_left : Option (Grid 12) := box27686_8_gram206_leftRows.map Grid.ofRows
private theorem box27686_8_gram206_left_eq : splitChild? row27686Orientation.signs box27686_8_gram206_run0 0 0 1 10 (41348115526885) false = box27686_8_gram206_left := by decide +kernel

private def box27686_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram206_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram206_right : Option (Grid 12) := box27686_8_gram206_rightRows.map Grid.ofRows
private theorem box27686_8_gram206_right_eq : splitChild? row27686Orientation.signs box27686_8_gram206_run0 0 0 1 10 (41348115526885) true = box27686_8_gram206_right := by decide +kernel

private def box27686_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram206_left.bind (run row27686Orientation.signs 16 0x8490984080949084849384a143a143818471983084a7a3878173807387a1a471))).map Grid.toRows)
private def box27686_8_gram207_run0 : Option (Grid 12) := box27686_8_gram207_run0Rows.map Grid.ofRows
private theorem box27686_8_gram207_run0_eq : (box27686_8_gram206_left.bind (run row27686Orientation.signs 16 0x8490984080949084849384a143a143818471983084a7a3878173807387a1a471)) = box27686_8_gram207_run0 := by decide +kernel

private theorem box27686_8_gram207_run : box27686_8_gram206_left.bind (run row27686Orientation.signs 16 0x8490984080949084849384a143a143818471983084a7a3878173807387a1a471) = box27686_8_gram207_run0 :=
  box27686_8_gram207_run0_eq

def box27686_8_gram207 : Tree 12 := .close 16 0x8490984080949084849384a143a143818471983084a7a3878173807387a1a471
private theorem box27686_8_gram207_checked : box27686_8_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram207_run (by decide +kernel)

private def box27686_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram206_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_8_gram208_run0 : Option (Grid 12) := box27686_8_gram208_run0Rows.map Grid.ofRows
private theorem box27686_8_gram208_run0_eq : (box27686_8_gram206_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_8_gram208_run0 := by decide +kernel

private theorem box27686_8_gram208_run : box27686_8_gram206_right.bind (run row27686Orientation.signs 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_8_gram208_run0 :=
  box27686_8_gram208_run0_eq

def box27686_8_gram208 : Tree 12 := .close 17 0x87a187418490981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_8_gram208_checked : box27686_8_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram208_run (by decide +kernel)

def box27686_8_gram206 : Tree 12 := .split 1 0x7031 1 10 (41348115526885) box27686_8_gram207 box27686_8_gram208
private theorem box27686_8_gram206_checked : box27686_8_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram206_run box27686_8_gram206_left_eq box27686_8_gram206_right_eq box27686_8_gram207_checked box27686_8_gram208_checked

private def box27686_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram205_right.bind (run row27686Orientation.signs 18 0x8174849387a143719810917497838073703243819871847184a79174817387a1a4719731))).map Grid.toRows)
private def box27686_8_gram209_run0 : Option (Grid 12) := box27686_8_gram209_run0Rows.map Grid.ofRows
private theorem box27686_8_gram209_run0_eq : (box27686_8_gram205_right.bind (run row27686Orientation.signs 18 0x8174849387a143719810917497838073703243819871847184a79174817387a1a4719731)) = box27686_8_gram209_run0 := by decide +kernel

private theorem box27686_8_gram209_run : box27686_8_gram205_right.bind (run row27686Orientation.signs 18 0x8174849387a143719810917497838073703243819871847184a79174817387a1a4719731) = box27686_8_gram209_run0 :=
  box27686_8_gram209_run0_eq

def box27686_8_gram209 : Tree 12 := .close 18 0x8174849387a143719810917497838073703243819871847184a79174817387a1a4719731
private theorem box27686_8_gram209_checked : box27686_8_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram209_run (by decide +kernel)

def box27686_8_gram205 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram206 box27686_8_gram209
private theorem box27686_8_gram205_checked : box27686_8_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram204_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram205_run box27686_8_gram205_left_eq box27686_8_gram205_right_eq box27686_8_gram206_checked box27686_8_gram209_checked

private theorem box27686_8_gram210_run : box27686_8_gram204_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram204_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram204_right

private def box27686_8_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram204_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram210_left : Option (Grid 12) := box27686_8_gram210_leftRows.map Grid.ofRows
private theorem box27686_8_gram210_left_eq : splitChild? row27686Orientation.signs box27686_8_gram204_right 0 0 1 7 (-88234466724836) false = box27686_8_gram210_left := by decide +kernel

private def box27686_8_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram204_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram210_right : Option (Grid 12) := box27686_8_gram210_rightRows.map Grid.ofRows
private theorem box27686_8_gram210_right_eq : splitChild? row27686Orientation.signs box27686_8_gram204_right 0 0 1 7 (-88234466724836) true = box27686_8_gram210_right := by decide +kernel

private def box27686_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram210_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_8_gram211_run0 : Option (Grid 12) := box27686_8_gram211_run0Rows.map Grid.ofRows
private theorem box27686_8_gram211_run0_eq : (box27686_8_gram210_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_8_gram211_run0 := by decide +kernel

private theorem box27686_8_gram211_run : box27686_8_gram210_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_8_gram211_run0 :=
  box27686_8_gram211_run0_eq

private def box27686_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram211_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram211_left : Option (Grid 12) := box27686_8_gram211_leftRows.map Grid.ofRows
private theorem box27686_8_gram211_left_eq : splitChild? row27686Orientation.signs box27686_8_gram211_run0 0 0 1 10 (41348115526885) false = box27686_8_gram211_left := by decide +kernel

private def box27686_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram211_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram211_right : Option (Grid 12) := box27686_8_gram211_rightRows.map Grid.ofRows
private theorem box27686_8_gram211_right_eq : splitChild? row27686Orientation.signs box27686_8_gram211_run0 0 0 1 10 (41348115526885) true = box27686_8_gram211_right := by decide +kernel

private def box27686_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram211_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_8_gram212_run0 : Option (Grid 12) := box27686_8_gram212_run0Rows.map Grid.ofRows
private theorem box27686_8_gram212_run0_eq : (box27686_8_gram211_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_8_gram212_run0 := by decide +kernel

private theorem box27686_8_gram212_run : box27686_8_gram211_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_8_gram212_run0 :=
  box27686_8_gram212_run0_eq

def box27686_8_gram212 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_8_gram212_checked : box27686_8_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram212_run (by decide +kernel)

private def box27686_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram211_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_8_gram213_run0 : Option (Grid 12) := box27686_8_gram213_run0Rows.map Grid.ofRows
private theorem box27686_8_gram213_run0_eq : (box27686_8_gram211_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_8_gram213_run0 := by decide +kernel

private theorem box27686_8_gram213_run : box27686_8_gram211_right.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371) = box27686_8_gram213_run0 :=
  box27686_8_gram213_run0_eq

def box27686_8_gram213 : Tree 12 := .close 14 0x87418490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_8_gram213_checked : box27686_8_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram213_run (by decide +kernel)

def box27686_8_gram211 : Tree 12 := .split 2 0x84717031 1 10 (41348115526885) box27686_8_gram212 box27686_8_gram213
private theorem box27686_8_gram211_checked : box27686_8_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram211_run box27686_8_gram211_left_eq box27686_8_gram211_right_eq box27686_8_gram212_checked box27686_8_gram213_checked

private def box27686_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram210_right.bind (run row27686Orientation.signs 17 0x874184908190981091749783807387a19840983084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_8_gram214_run0 : Option (Grid 12) := box27686_8_gram214_run0Rows.map Grid.ofRows
private theorem box27686_8_gram214_run0_eq : (box27686_8_gram210_right.bind (run row27686Orientation.signs 17 0x874184908190981091749783807387a19840983084a78173807387a1a47184717031)) = box27686_8_gram214_run0 := by decide +kernel

private theorem box27686_8_gram214_run : box27686_8_gram210_right.bind (run row27686Orientation.signs 17 0x874184908190981091749783807387a19840983084a78173807387a1a47184717031) = box27686_8_gram214_run0 :=
  box27686_8_gram214_run0_eq

def box27686_8_gram214 : Tree 12 := .close 17 0x874184908190981091749783807387a19840983084a78173807387a1a47184717031
private theorem box27686_8_gram214_checked : box27686_8_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram214_run (by decide +kernel)

def box27686_8_gram210 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram211 box27686_8_gram214
private theorem box27686_8_gram210_checked : box27686_8_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram204_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram210_run box27686_8_gram210_left_eq box27686_8_gram210_right_eq box27686_8_gram211_checked box27686_8_gram214_checked

def box27686_8_gram204 : Tree 12 := .split 0 0x0 3 7 (-11435552781389) box27686_8_gram205 box27686_8_gram210
private theorem box27686_8_gram204_checked : box27686_8_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram203_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram204_run box27686_8_gram204_left_eq box27686_8_gram204_right_eq box27686_8_gram205_checked box27686_8_gram210_checked

private def box27686_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram203_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram215_run0 : Option (Grid 12) := box27686_8_gram215_run0Rows.map Grid.ofRows
private theorem box27686_8_gram215_run0_eq : (box27686_8_gram203_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram215_run0 := by decide +kernel

private theorem box27686_8_gram215_run : box27686_8_gram203_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram215_run0 :=
  box27686_8_gram215_run0_eq

private def box27686_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
private def box27686_8_gram215_left : Option (Grid 12) := box27686_8_gram215_leftRows.map Grid.ofRows
private theorem box27686_8_gram215_left_eq : splitChild? row27686Orientation.signs box27686_8_gram215_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram215_left := by decide +kernel

private def box27686_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
private def box27686_8_gram215_right : Option (Grid 12) := box27686_8_gram215_rightRows.map Grid.ofRows
private theorem box27686_8_gram215_right_eq : splitChild? row27686Orientation.signs box27686_8_gram215_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram215_right := by decide +kernel

private theorem box27686_8_gram216_run : box27686_8_gram215_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram215_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram215_left

private def box27686_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram216_left : Option (Grid 12) := box27686_8_gram216_leftRows.map Grid.ofRows
private theorem box27686_8_gram216_left_eq : splitChild? row27686Orientation.signs box27686_8_gram215_left 0 0 1 7 (-88234466724836) false = box27686_8_gram216_left := by decide +kernel

private def box27686_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram216_right : Option (Grid 12) := box27686_8_gram216_rightRows.map Grid.ofRows
private theorem box27686_8_gram216_right_eq : splitChild? row27686Orientation.signs box27686_8_gram215_left 0 0 1 7 (-88234466724836) true = box27686_8_gram216_right := by decide +kernel

private def box27686_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram216_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a3a4715471a3717031))).map Grid.toRows)
private def box27686_8_gram217_run0 : Option (Grid 12) := box27686_8_gram217_run0Rows.map Grid.ofRows
private theorem box27686_8_gram217_run0_eq : (box27686_8_gram216_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a3a4715471a3717031)) = box27686_8_gram217_run0 := by decide +kernel

private theorem box27686_8_gram217_run : box27686_8_gram216_left.bind (run row27686Orientation.signs 12 0x974097419140403191434371437587a3a4715471a3717031) = box27686_8_gram217_run0 :=
  box27686_8_gram217_run0_eq

private def box27686_8_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram217_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram217_left : Option (Grid 12) := box27686_8_gram217_leftRows.map Grid.ofRows
private theorem box27686_8_gram217_left_eq : splitChild? row27686Orientation.signs box27686_8_gram217_run0 0 0 1 10 (88234466724835) false = box27686_8_gram217_left := by decide +kernel

private def box27686_8_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram217_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram217_right : Option (Grid 12) := box27686_8_gram217_rightRows.map Grid.ofRows
private theorem box27686_8_gram217_right_eq : splitChild? row27686Orientation.signs box27686_8_gram217_run0 0 0 1 10 (88234466724835) true = box27686_8_gram217_right := by decide +kernel

private def box27686_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram217_left.bind (run row27686Orientation.signs 4 0x81748493987187a1))).map Grid.toRows)
private def box27686_8_gram218_run0 : Option (Grid 12) := box27686_8_gram218_run0Rows.map Grid.ofRows
private theorem box27686_8_gram218_run0_eq : (box27686_8_gram217_left.bind (run row27686Orientation.signs 4 0x81748493987187a1)) = box27686_8_gram218_run0 := by decide +kernel

private theorem box27686_8_gram218_run : box27686_8_gram217_left.bind (run row27686Orientation.signs 4 0x81748493987187a1) = box27686_8_gram218_run0 :=
  box27686_8_gram218_run0_eq

def box27686_8_gram218 : Tree 12 := .close 4 0x81748493987187a1
private theorem box27686_8_gram218_checked : box27686_8_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram218_run (by decide +kernel)

private def box27686_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram217_right.bind (run row27686Orientation.signs 16 0xa1848174849387a184a1a481987184718493817387a1987187a3a471a371a341))).map Grid.toRows)
private def box27686_8_gram219_run0 : Option (Grid 12) := box27686_8_gram219_run0Rows.map Grid.ofRows
private theorem box27686_8_gram219_run0_eq : (box27686_8_gram217_right.bind (run row27686Orientation.signs 16 0xa1848174849387a184a1a481987184718493817387a1987187a3a471a371a341)) = box27686_8_gram219_run0 := by decide +kernel

private theorem box27686_8_gram219_run : box27686_8_gram217_right.bind (run row27686Orientation.signs 16 0xa1848174849387a184a1a481987184718493817387a1987187a3a471a371a341) = box27686_8_gram219_run0 :=
  box27686_8_gram219_run0_eq

def box27686_8_gram219 : Tree 12 := .close 16 0xa1848174849387a184a1a481987184718493817387a1987187a3a471a371a341
private theorem box27686_8_gram219_checked : box27686_8_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram219_run (by decide +kernel)

def box27686_8_gram217 : Tree 12 := .split 12 0x974097419140403191434371437587a3a4715471a3717031 1 10 (88234466724835) box27686_8_gram218 box27686_8_gram219
private theorem box27686_8_gram217_checked : box27686_8_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram217_run box27686_8_gram217_left_eq box27686_8_gram217_right_eq box27686_8_gram218_checked box27686_8_gram219_checked

private def box27686_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram216_right.bind (run row27686Orientation.signs 32 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471874121303210849381732173807387a19871974191402130817387a14031321081732173914387a143714375817387a15471327087a375a375a1a37197317031))).map Grid.toRows)
private def box27686_8_gram220_run0 : Option (Grid 12) := box27686_8_gram220_run0Rows.map Grid.ofRows
private theorem box27686_8_gram220_run0_eq : (box27686_8_gram216_right.bind (run row27686Orientation.signs 32 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471874121303210849381732173807387a19871974191402130817387a14031321081732173914387a143714375817387a15471327087a375a375a1a37197317031)) = box27686_8_gram220_run0 := by decide +kernel

private def box27686_8_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram220_run0.bind (run row27686Orientation.signs 32 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471))).map Grid.toRows)
private def box27686_8_gram220_run32 : Option (Grid 12) := box27686_8_gram220_run32Rows.map Grid.ofRows
private theorem box27686_8_gram220_run32_eq : (box27686_8_gram220_run0.bind (run row27686Orientation.signs 32 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471)) = box27686_8_gram220_run32 := by decide +kernel

private def box27686_8_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram220_run32.bind (run row27686Orientation.signs 6 0xb39891749783908381738073))).map Grid.toRows)
private def box27686_8_gram220_run64 : Option (Grid 12) := box27686_8_gram220_run64Rows.map Grid.ofRows
private theorem box27686_8_gram220_run64_eq : (box27686_8_gram220_run32.bind (run row27686Orientation.signs 6 0xb39891749783908381738073)) = box27686_8_gram220_run64 := by decide +kernel

private theorem box27686_8_gram220_run : box27686_8_gram216_right.bind (run row27686Orientation.signs 70 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471874121303210849381732173807387a19871974191402130817387a14031321081732173914387a143714375817387a15471327087a375a375a1a37197317031) = box27686_8_gram220_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471874121303210849381732173807387a19871974191402130817387a14031321081732173914387a143714375817387a15471327087a375a375a1a37197317031 box27686_8_gram220_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471 box27686_8_gram220_run32_eq (box27686_8_gram220_run64_eq))

private def box27686_8_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram220_run64 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram220_left : Option (Grid 12) := box27686_8_gram220_leftRows.map Grid.ofRows
private theorem box27686_8_gram220_left_eq : splitChild? row27686Orientation.signs box27686_8_gram220_run64 0 0 1 10 (88234466724835) false = box27686_8_gram220_left := by decide +kernel

private def box27686_8_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram220_run64 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram220_right : Option (Grid 12) := box27686_8_gram220_rightRows.map Grid.ofRows
private theorem box27686_8_gram220_right_eq : splitChild? row27686Orientation.signs box27686_8_gram220_run64 0 0 1 10 (88234466724835) true = box27686_8_gram220_right := by decide +kernel

private def box27686_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram220_left.bind (run row27686Orientation.signs 3 0xa187817487a1))).map Grid.toRows)
private def box27686_8_gram221_run0 : Option (Grid 12) := box27686_8_gram221_run0Rows.map Grid.ofRows
private theorem box27686_8_gram221_run0_eq : (box27686_8_gram220_left.bind (run row27686Orientation.signs 3 0xa187817487a1)) = box27686_8_gram221_run0 := by decide +kernel

private theorem box27686_8_gram221_run : box27686_8_gram220_left.bind (run row27686Orientation.signs 3 0xa187817487a1) = box27686_8_gram221_run0 :=
  box27686_8_gram221_run0_eq

def box27686_8_gram221 : Tree 12 := .close 3 0xa187817487a1
private theorem box27686_8_gram221_checked : box27686_8_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram221_run (by decide +kernel)

private def box27686_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram220_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287b794b184718491748174849397839873827387a153714371974187419140321071849174b19397839083987381732173807387a1809184719741874191402130))).map Grid.toRows)
private def box27686_8_gram222_run0 : Option (Grid 12) := box27686_8_gram222_run0Rows.map Grid.ofRows
private theorem box27686_8_gram222_run0_eq : (box27686_8_gram220_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287b794b184718491748174849397839873827387a153714371974187419140321071849174b19397839083987381732173807387a1809184719741874191402130)) = box27686_8_gram222_run0 := by decide +kernel

private def box27686_8_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram222_run0.bind (run row27686Orientation.signs 14 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287))).map Grid.toRows)
private def box27686_8_gram222_run32 : Option (Grid 12) := box27686_8_gram222_run32Rows.map Grid.ofRows
private theorem box27686_8_gram222_run32_eq : (box27686_8_gram222_run0.bind (run row27686Orientation.signs 14 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287)) = box27686_8_gram222_run32 := by decide +kernel

private theorem box27686_8_gram222_run : box27686_8_gram220_right.bind (run row27686Orientation.signs 46 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287b794b184718491748174849397839873827387a153714371974187419140321071849174b19397839083987381732173807387a1809184719741874191402130) = box27686_8_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287b794b184718491748174849397839873827387a153714371974187419140321071849174b19397839083987381732173807387a1809184719741874191402130 box27686_8_gram222_run0_eq (box27686_8_gram222_run32_eq)

def box27686_8_gram222 : Tree 12 := .close 46 0x52b6b284b573b2738273527387a175a1b781b4814281b398b1984287b794b184718491748174849397839873827387a153714371974187419140321071849174b19397839083987381732173807387a1809184719741874191402130
private theorem box27686_8_gram222_checked : box27686_8_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram222_run (by decide +kernel)

def box27686_8_gram220 : Tree 12 := .split 70 0xb3989174978390838173807387a18741984081738073703287a18091847187413210917497838173217387a18471817387a18741213032108493817387a18471874198408173217387a18471874121303210849381732173807387a19871974191402130817387a14031321081732173914387a143714375817387a15471327087a375a375a1a37197317031 1 10 (88234466724835) box27686_8_gram221 box27686_8_gram222
private theorem box27686_8_gram220_checked : box27686_8_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram220_run box27686_8_gram220_left_eq box27686_8_gram220_right_eq box27686_8_gram221_checked box27686_8_gram222_checked

def box27686_8_gram216 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram217 box27686_8_gram220
private theorem box27686_8_gram216_checked : box27686_8_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram216_run box27686_8_gram216_left_eq box27686_8_gram216_right_eq box27686_8_gram217_checked box27686_8_gram220_checked

private theorem box27686_8_gram223_run : box27686_8_gram215_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram215_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram215_right

private def box27686_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram223_left : Option (Grid 12) := box27686_8_gram223_leftRows.map Grid.ofRows
private theorem box27686_8_gram223_left_eq : splitChild? row27686Orientation.signs box27686_8_gram215_right 0 0 1 7 (-88234466724836) false = box27686_8_gram223_left := by decide +kernel

private def box27686_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram215_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram223_right : Option (Grid 12) := box27686_8_gram223_rightRows.map Grid.ofRows
private theorem box27686_8_gram223_right_eq : splitChild? row27686Orientation.signs box27686_8_gram215_right 0 0 1 7 (-88234466724836) true = box27686_8_gram223_right := by decide +kernel

private def box27686_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram223_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031))).map Grid.toRows)
private def box27686_8_gram224_run0 : Option (Grid 12) := box27686_8_gram224_run0Rows.map Grid.ofRows
private theorem box27686_8_gram224_run0_eq : (box27686_8_gram223_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031)) = box27686_8_gram224_run0 := by decide +kernel

private theorem box27686_8_gram224_run : box27686_8_gram223_left.bind (run row27686Orientation.signs 7 0x849391434371437575a154717031) = box27686_8_gram224_run0 :=
  box27686_8_gram224_run0_eq

private def box27686_8_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram224_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram224_left : Option (Grid 12) := box27686_8_gram224_leftRows.map Grid.ofRows
private theorem box27686_8_gram224_left_eq : splitChild? row27686Orientation.signs box27686_8_gram224_run0 0 0 1 10 (88234466724835) false = box27686_8_gram224_left := by decide +kernel

private def box27686_8_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram224_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram224_right : Option (Grid 12) := box27686_8_gram224_rightRows.map Grid.ofRows
private theorem box27686_8_gram224_right_eq : splitChild? row27686Orientation.signs box27686_8_gram224_run0 0 0 1 10 (88234466724835) true = box27686_8_gram224_right := by decide +kernel

private def box27686_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram224_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371))).map Grid.toRows)
private def box27686_8_gram225_run0 : Option (Grid 12) := box27686_8_gram225_run0Rows.map Grid.ofRows
private theorem box27686_8_gram225_run0_eq : (box27686_8_gram224_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371)) = box27686_8_gram225_run0 := by decide +kernel

private theorem box27686_8_gram225_run : box27686_8_gram224_left.bind (run row27686Orientation.signs 10 0x87a187418490981084738173807387a187a3a371) = box27686_8_gram225_run0 :=
  box27686_8_gram225_run0_eq

def box27686_8_gram225 : Tree 12 := .close 10 0x87a187418490981084738173807387a187a3a371
private theorem box27686_8_gram225_checked : box27686_8_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram225_run (by decide +kernel)

private def box27686_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram224_right.bind (run row27686Orientation.signs 18 0x87a1879197317184917481748493978387a18471981084738173807387a187a3a341a471))).map Grid.toRows)
private def box27686_8_gram226_run0 : Option (Grid 12) := box27686_8_gram226_run0Rows.map Grid.ofRows
private theorem box27686_8_gram226_run0_eq : (box27686_8_gram224_right.bind (run row27686Orientation.signs 18 0x87a1879197317184917481748493978387a18471981084738173807387a187a3a341a471)) = box27686_8_gram226_run0 := by decide +kernel

private theorem box27686_8_gram226_run : box27686_8_gram224_right.bind (run row27686Orientation.signs 18 0x87a1879197317184917481748493978387a18471981084738173807387a187a3a341a471) = box27686_8_gram226_run0 :=
  box27686_8_gram226_run0_eq

def box27686_8_gram226 : Tree 12 := .close 18 0x87a1879197317184917481748493978387a18471981084738173807387a187a3a341a471
private theorem box27686_8_gram226_checked : box27686_8_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram226_run (by decide +kernel)

def box27686_8_gram224 : Tree 12 := .split 7 0x849391434371437575a154717031 1 10 (88234466724835) box27686_8_gram225 box27686_8_gram226
private theorem box27686_8_gram224_checked : box27686_8_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram223_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram224_run box27686_8_gram224_left_eq box27686_8_gram224_right_eq box27686_8_gram225_checked box27686_8_gram226_checked

private def box27686_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram223_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_8_gram227_run0 : Option (Grid 12) := box27686_8_gram227_run0Rows.map Grid.ofRows
private theorem box27686_8_gram227_run0_eq : (box27686_8_gram223_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_8_gram227_run0 := by decide +kernel

private theorem box27686_8_gram227_run : box27686_8_gram223_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_8_gram227_run0 :=
  box27686_8_gram227_run0_eq

private def box27686_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram227_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram227_left : Option (Grid 12) := box27686_8_gram227_leftRows.map Grid.ofRows
private theorem box27686_8_gram227_left_eq : splitChild? row27686Orientation.signs box27686_8_gram227_run0 0 0 1 10 (88234466724835) false = box27686_8_gram227_left := by decide +kernel

private def box27686_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram227_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram227_right : Option (Grid 12) := box27686_8_gram227_rightRows.map Grid.ofRows
private theorem box27686_8_gram227_right_eq : splitChild? row27686Orientation.signs box27686_8_gram227_run0 0 0 1 10 (88234466724835) true = box27686_8_gram227_right := by decide +kernel

private def box27686_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram227_left.bind (run row27686Orientation.signs 16 0xa187817487a18741849098408173807387a1847184a58573817387a154a1a471))).map Grid.toRows)
private def box27686_8_gram228_run0 : Option (Grid 12) := box27686_8_gram228_run0Rows.map Grid.ofRows
private theorem box27686_8_gram228_run0_eq : (box27686_8_gram227_left.bind (run row27686Orientation.signs 16 0xa187817487a18741849098408173807387a1847184a58573817387a154a1a471)) = box27686_8_gram228_run0 := by decide +kernel

private theorem box27686_8_gram228_run : box27686_8_gram227_left.bind (run row27686Orientation.signs 16 0xa187817487a18741849098408173807387a1847184a58573817387a154a1a471) = box27686_8_gram228_run0 :=
  box27686_8_gram228_run0_eq

def box27686_8_gram228 : Tree 12 := .close 16 0xa187817487a18741849098408173807387a1847184a58573817387a154a1a471
private theorem box27686_8_gram228_checked : box27686_8_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram228_run (by decide +kernel)

private def box27686_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram227_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7948493b19398738173217387a1439187419731b398917484939783817387a18741984021308493817387a1847197419810847381738073914387a1537143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_8_gram229_run0 : Option (Grid 12) := box27686_8_gram229_run0Rows.map Grid.ofRows
private theorem box27686_8_gram229_run0_eq : (box27686_8_gram227_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7948493b19398738173217387a1439187419731b398917484939783817387a18741984021308493817387a1847197419810847381738073914387a1537143714375817387a175a154a1a471)) = box27686_8_gram229_run0 := by decide +kernel

private def box27686_8_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram229_run0.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b753b78187413210b398b198b7948493b193987381732173))).map Grid.toRows)
private def box27686_8_gram229_run32 : Option (Grid 12) := box27686_8_gram229_run32Rows.map Grid.ofRows
private theorem box27686_8_gram229_run32_eq : (box27686_8_gram229_run0.bind (run row27686Orientation.signs 16 0x52b6b573b2735273b753b78187413210b398b198b7948493b193987381732173)) = box27686_8_gram229_run32 := by decide +kernel

private theorem box27686_8_gram229_run : box27686_8_gram227_right.bind (run row27686Orientation.signs 48 0x52b6b573b2735273b753b78187413210b398b198b7948493b19398738173217387a1439187419731b398917484939783817387a18741984021308493817387a1847197419810847381738073914387a1537143714375817387a175a154a1a471) = box27686_8_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b573b2735273b753b78187413210b398b198b7948493b19398738173217387a1439187419731b398917484939783817387a18741984021308493817387a1847197419810847381738073914387a1537143714375817387a175a154a1a471 box27686_8_gram229_run0_eq (box27686_8_gram229_run32_eq)

def box27686_8_gram229 : Tree 12 := .close 48 0x52b6b573b2735273b753b78187413210b398b198b7948493b19398738173217387a1439187419731b398917484939783817387a18741984021308493817387a1847197419810847381738073914387a1537143714375817387a175a154a1a471
private theorem box27686_8_gram229_checked : box27686_8_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram229_run (by decide +kernel)

def box27686_8_gram227 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (88234466724835) box27686_8_gram228 box27686_8_gram229
private theorem box27686_8_gram227_checked : box27686_8_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram223_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram227_run box27686_8_gram227_left_eq box27686_8_gram227_right_eq box27686_8_gram228_checked box27686_8_gram229_checked

def box27686_8_gram223 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram224 box27686_8_gram227
private theorem box27686_8_gram223_checked : box27686_8_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram223_run box27686_8_gram223_left_eq box27686_8_gram223_right_eq box27686_8_gram224_checked box27686_8_gram227_checked

def box27686_8_gram215 : Tree 12 := .split 1 0x75a1 3 7 (-11435552781389) box27686_8_gram216 box27686_8_gram223
private theorem box27686_8_gram215_checked : box27686_8_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram203_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram215_run box27686_8_gram215_left_eq box27686_8_gram215_right_eq box27686_8_gram216_checked box27686_8_gram223_checked

def box27686_8_gram203 : Tree 12 := .split 0 0x0 1 10 (64791291125860) box27686_8_gram204 box27686_8_gram215
private theorem box27686_8_gram203_checked : box27686_8_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram202_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram203_run box27686_8_gram203_left_eq box27686_8_gram203_right_eq box27686_8_gram204_checked box27686_8_gram215_checked

private def box27686_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram202_right.bind (run row27686Orientation.signs 28 0x217371327321213032102173732121303210a2732173732121303210217373212130321021732130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_8_gram230_run0 : Option (Grid 12) := box27686_8_gram230_run0Rows.map Grid.ofRows
private theorem box27686_8_gram230_run0_eq : (box27686_8_gram202_right.bind (run row27686Orientation.signs 28 0x217371327321213032102173732121303210a2732173732121303210217373212130321021732130321021732130321021733270a3717031)) = box27686_8_gram230_run0 := by decide +kernel

private theorem box27686_8_gram230_run : box27686_8_gram202_right.bind (run row27686Orientation.signs 28 0x217371327321213032102173732121303210a2732173732121303210217373212130321021732130321021732130321021733270a3717031) = box27686_8_gram230_run0 :=
  box27686_8_gram230_run0_eq

private def box27686_8_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram230_run0 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram230_left : Option (Grid 12) := box27686_8_gram230_leftRows.map Grid.ofRows
private theorem box27686_8_gram230_left_eq : splitChild? row27686Orientation.signs box27686_8_gram230_run0 0 0 1 10 (64791291125860) false = box27686_8_gram230_left := by decide +kernel

private def box27686_8_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram230_run0 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram230_right : Option (Grid 12) := box27686_8_gram230_rightRows.map Grid.ofRows
private theorem box27686_8_gram230_right_eq : splitChild? row27686Orientation.signs box27686_8_gram230_run0 0 0 1 10 (64791291125860) true = box27686_8_gram230_right := by decide +kernel

private def box27686_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram230_left.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a18091437192718271973191809810917497838273817380734372713287a1a9414231732198402130321084a78173217380734372703287a142a1a4718471a27142317031732121303210))).map Grid.toRows)
private def box27686_8_gram231_run0 : Option (Grid 12) := box27686_8_gram231_run0Rows.map Grid.ofRows
private theorem box27686_8_gram231_run0_eq : (box27686_8_gram230_left.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a18091437192718271973191809810917497838273817380734372713287a1a9414231732198402130321084a78173217380734372703287a142a1a4718471a27142317031732121303210)) = box27686_8_gram231_run0 := by decide +kernel

private def box27686_8_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram231_run0.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a180914371927182719731))).map Grid.toRows)
private def box27686_8_gram231_run32 : Option (Grid 12) := box27686_8_gram231_run32Rows.map Grid.ofRows
private theorem box27686_8_gram231_run32_eq : (box27686_8_gram231_run0.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a180914371927182719731)) = box27686_8_gram231_run32 := by decide +kernel

private def box27686_8_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram231_run32.bind (run row27686Orientation.signs 23 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174))).map Grid.toRows)
private def box27686_8_gram231_run64 : Option (Grid 12) := box27686_8_gram231_run64Rows.map Grid.ofRows
private theorem box27686_8_gram231_run64_eq : (box27686_8_gram231_run32.bind (run row27686Orientation.signs 23 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174)) = box27686_8_gram231_run64 := by decide +kernel

private theorem box27686_8_gram231_run : box27686_8_gram230_left.bind (run row27686Orientation.signs 87 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a18091437192718271973191809810917497838273817380734372713287a1a9414231732198402130321084a78173217380734372703287a142a1a4718471a27142317031732121303210) = box27686_8_gram231_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a18091437192718271973191809810917497838273817380734372713287a1a9414231732198402130321084a78173217380734372703287a142a1a4718471a27142317031732121303210 box27686_8_gram231_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a180914371927182719731 box27686_8_gram231_run32_eq (box27686_8_gram231_run64_eq))

def box27686_8_gram231 : Tree 12 := .close 87 0xb273b763b792b382637276329281827197417321b2909180823021309810321063b996b8b398b098718492749174b08390838173217396726372803292a18091a9819781847182719741423186218490918082309810b398b794917497839083803287a18091437192718271973191809810917497838273817380734372713287a1a9414231732198402130321084a78173217380734372703287a142a1a4718471a27142317031732121303210
private theorem box27686_8_gram231_checked : box27686_8_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram231_run (by decide +kernel)

private def box27686_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram230_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18173637287a181732173713287a153714231703173212130321081732173713287a175a173212130321081732173713287a173212130321087a32173a072a371a271732121303210))).map Grid.toRows)
private def box27686_8_gram232_run0 : Option (Grid 12) := box27686_8_gram232_run0Rows.map Grid.ofRows
private theorem box27686_8_gram232_run0_eq : (box27686_8_gram230_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a18173637287a181732173713287a153714231703173212130321081732173713287a175a173212130321081732173713287a173212130321087a32173a072a371a271732121303210)) = box27686_8_gram232_run0 := by decide +kernel

private def box27686_8_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram232_run0.bind (run row27686Orientation.signs 10 0x817387a1817387a1817387a18173637287a18173))).map Grid.toRows)
private def box27686_8_gram232_run32 : Option (Grid 12) := box27686_8_gram232_run32Rows.map Grid.ofRows
private theorem box27686_8_gram232_run32_eq : (box27686_8_gram232_run0.bind (run row27686Orientation.signs 10 0x817387a1817387a1817387a18173637287a18173)) = box27686_8_gram232_run32 := by decide +kernel

private theorem box27686_8_gram232_run : box27686_8_gram230_right.bind (run row27686Orientation.signs 42 0x817387a1817387a1817387a18173637287a181732173713287a153714231703173212130321081732173713287a175a173212130321081732173713287a173212130321087a32173a072a371a271732121303210) = box27686_8_gram232_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x817387a1817387a1817387a18173637287a181732173713287a153714231703173212130321081732173713287a175a173212130321081732173713287a173212130321087a32173a072a371a271732121303210 box27686_8_gram232_run0_eq (box27686_8_gram232_run32_eq)

private def box27686_8_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram232_run32 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram232_left : Option (Grid 12) := box27686_8_gram232_leftRows.map Grid.ofRows
private theorem box27686_8_gram232_left_eq : splitChild? row27686Orientation.signs box27686_8_gram232_run32 0 0 1 10 (88234466724835) false = box27686_8_gram232_left := by decide +kernel

private def box27686_8_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram232_run32 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram232_right : Option (Grid 12) := box27686_8_gram232_rightRows.map Grid.ofRows
private theorem box27686_8_gram232_right_eq : splitChild? row27686Orientation.signs box27686_8_gram232_run32 0 0 1 10 (88234466724835) true = box27686_8_gram232_right := by decide +kernel

private def box27686_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram232_left.bind (run row27686Orientation.signs 32 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021a9409840a97491748493a9839783a273827381736152803287a184a14371a321a021984084a7a2738273527381738073437287a175a142a1a4718471a271a321))).map Grid.toRows)
private def box27686_8_gram233_run0 : Option (Grid 12) := box27686_8_gram233_run0Rows.map Grid.ofRows
private theorem box27686_8_gram233_run0_eq : (box27686_8_gram232_left.bind (run row27686Orientation.signs 32 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021a9409840a97491748493a9839783a273827381736152803287a184a14371a321a021984084a7a2738273527381738073437287a175a142a1a4718471a271a321)) = box27686_8_gram233_run0 := by decide +kernel

private def box27686_8_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram233_run0.bind (run row27686Orientation.signs 32 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021))).map Grid.toRows)
private def box27686_8_gram233_run32 : Option (Grid 12) := box27686_8_gram233_run32Rows.map Grid.ofRows
private theorem box27686_8_gram233_run32_eq : (box27686_8_gram233_run0.bind (run row27686Orientation.signs 32 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021)) = box27686_8_gram233_run32 := by decide +kernel

private def box27686_8_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram233_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_8_gram233_run64 : Option (Grid 12) := box27686_8_gram233_run64Rows.map Grid.ofRows
private theorem box27686_8_gram233_run64_eq : (box27686_8_gram233_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_8_gram233_run64 := by decide +kernel

private theorem box27686_8_gram233_run : box27686_8_gram232_left.bind (run row27686Orientation.signs 65 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021a9409840a97491748493a9839783a273827381736152803287a184a14371a321a021984084a7a2738273527381738073437287a175a142a1a4718471a271a321) = box27686_8_gram233_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021a9409840a97491748493a9839783a273827381736152803287a184a14371a321a021984084a7a2738273527381738073437287a175a142a1a4718471a271a321 box27686_8_gram233_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021 box27686_8_gram233_run32_eq (box27686_8_gram233_run64_eq))

def box27686_8_gram233 : Tree 12 := .close 65 0x409898b6803296a1a6918091a9818471827186219180a940984061a996b861a5a68591748493978382738173803287a185a1a9818571847182714031a6218621a021a9409840a97491748493a9839783a273827381736152803287a184a14371a321a021984084a7a2738273527381738073437287a175a142a1a4718471a271a321
private theorem box27686_8_gram233_checked : box27686_8_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram232_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram233_run (by decide +kernel)

private def box27686_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram232_right.bind (run row27686Orientation.signs 32 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321984061a584938273817380738432803287a142314031a621984082738173807361528432803287a1847143714231827352738173437287a175a142a1a471a271))).map Grid.toRows)
private def box27686_8_gram234_run0 : Option (Grid 12) := box27686_8_gram234_run0Rows.map Grid.ofRows
private theorem box27686_8_gram234_run0_eq : (box27686_8_gram232_right.bind (run row27686Orientation.signs 32 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321984061a584938273817380738432803287a142314031a621984082738173807361528432803287a1847143714231827352738173437287a175a142a1a471a271)) = box27686_8_gram234_run0 := by decide +kernel

private def box27686_8_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram234_run0.bind (run row27686Orientation.signs 32 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321))).map Grid.toRows)
private def box27686_8_gram234_run32 : Option (Grid 12) := box27686_8_gram234_run32Rows.map Grid.ofRows
private theorem box27686_8_gram234_run32_eq : (box27686_8_gram234_run0.bind (run row27686Orientation.signs 32 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321)) = box27686_8_gram234_run32 := by decide +kernel

private def box27686_8_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram234_run32.bind (run row27686Orientation.signs 12 0x7691968176818671986197619741862176216190916086b9))).map Grid.toRows)
private def box27686_8_gram234_run64 : Option (Grid 12) := box27686_8_gram234_run64Rows.map Grid.ofRows
private theorem box27686_8_gram234_run64_eq : (box27686_8_gram234_run32.bind (run row27686Orientation.signs 12 0x7691968176818671986197619741862176216190916086b9)) = box27686_8_gram234_run64 := by decide +kernel

private theorem box27686_8_gram234_run : box27686_8_gram232_right.bind (run row27686Orientation.signs 76 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321984061a584938273817380738432803287a142314031a621984082738173807361528432803287a1847143714231827352738173437287a175a142a1a471a271) = box27686_8_gram234_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321984061a584938273817380738432803287a142314031a621984082738173807361528432803287a1847143714231827352738173437287a175a142a1a471a271 box27686_8_gram234_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321 box27686_8_gram234_run32_eq (box27686_8_gram234_run64_eq))

def box27686_8_gram234 : Tree 12 := .close 76 0x7691968176818671986197619741862176216190916086b996b898b661a59174978381736072763287a196718261a6218621762163216021984096b861a59174849397838273817376a27632803287a184a1a62186216321984061a584938273817380738432803287a142314031a621984082738173807361528432803287a1847143714231827352738173437287a175a142a1a471a271
private theorem box27686_8_gram234_checked : box27686_8_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram232_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram234_run (by decide +kernel)

def box27686_8_gram232 : Tree 12 := .split 42 0x817387a1817387a1817387a18173637287a181732173713287a153714231703173212130321081732173713287a175a173212130321081732173713287a173212130321087a32173a072a371a271732121303210 1 10 (88234466724835) box27686_8_gram233 box27686_8_gram234
private theorem box27686_8_gram232_checked : box27686_8_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram230_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram232_run box27686_8_gram232_left_eq box27686_8_gram232_right_eq box27686_8_gram233_checked box27686_8_gram234_checked

def box27686_8_gram230 : Tree 12 := .split 28 0x217371327321213032102173732121303210a2732173732121303210217373212130321021732130321021732130321021733270a3717031 1 10 (64791291125860) box27686_8_gram231 box27686_8_gram232
private theorem box27686_8_gram230_checked : box27686_8_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram202_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram230_run box27686_8_gram230_left_eq box27686_8_gram230_right_eq box27686_8_gram231_checked box27686_8_gram232_checked

def box27686_8_gram202 : Tree 12 := .split 1 0x7032 1 7 (-64791291125861) box27686_8_gram203 box27686_8_gram230
theorem box27686_8_gram202_checked : box27686_8_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram202_run box27686_8_gram202_left_eq box27686_8_gram202_right_eq box27686_8_gram203_checked box27686_8_gram230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
