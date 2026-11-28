module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram0_right.bind (run row19941Orientation.signs 10 0x75326571632061207253615360526032b3515021))).map Grid.toRows)
private def box19941_14_gram214_run0 : Option (Grid 12) := box19941_14_gram214_run0Rows.map Grid.ofRows
private theorem box19941_14_gram214_run0_eq : (box19941_14_gram0_right.bind (run row19941Orientation.signs 10 0x75326571632061207253615360526032b3515021)) = box19941_14_gram214_run0 := by decide +kernel

private theorem box19941_14_gram214_run : box19941_14_gram0_right.bind (run row19941Orientation.signs 10 0x75326571632061207253615360526032b3515021) = box19941_14_gram214_run0 :=
  box19941_14_gram214_run0_eq

private def box19941_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_run0 0 0 4 11 (113852626956644) false).map Grid.toRows)
private def box19941_14_gram214_left : Option (Grid 12) := box19941_14_gram214_leftRows.map Grid.ofRows
private theorem box19941_14_gram214_left_eq : splitChild? row19941Orientation.signs box19941_14_gram214_run0 0 0 4 11 (113852626956644) false = box19941_14_gram214_left := by decide +kernel

private def box19941_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_run0 0 0 4 11 (113852626956644) true).map Grid.toRows)
private def box19941_14_gram214_right : Option (Grid 12) := box19941_14_gram214_rightRows.map Grid.ofRows
private theorem box19941_14_gram214_right_eq : splitChild? row19941Orientation.signs box19941_14_gram214_run0 0 0 4 11 (113852626956644) true = box19941_14_gram214_right := by decide +kernel

private theorem box19941_14_gram215_run : box19941_14_gram214_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram214_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram214_left

private def box19941_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_left 0 0 3 11 (-80837648262406) false).map Grid.toRows)
private def box19941_14_gram215_left : Option (Grid 12) := box19941_14_gram215_leftRows.map Grid.ofRows
private theorem box19941_14_gram215_left_eq : splitChild? row19941Orientation.signs box19941_14_gram214_left 0 0 3 11 (-80837648262406) false = box19941_14_gram215_left := by decide +kernel

private def box19941_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_left 0 0 3 11 (-80837648262406) true).map Grid.toRows)
private def box19941_14_gram215_right : Option (Grid 12) := box19941_14_gram215_rightRows.map Grid.ofRows
private theorem box19941_14_gram215_right_eq : splitChild? row19941Orientation.signs box19941_14_gram214_left 0 0 3 11 (-80837648262406) true = box19941_14_gram215_right := by decide +kernel

private theorem box19941_14_gram216_run : box19941_14_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram215_left

private def box19941_14_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram215_left 0 0 4 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram216_left : Option (Grid 12) := box19941_14_gram216_leftRows.map Grid.ofRows
private theorem box19941_14_gram216_left_eq : splitChild? row19941Orientation.signs box19941_14_gram215_left 0 0 4 11 (67499614214712) false = box19941_14_gram216_left := by decide +kernel

private def box19941_14_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram215_left 0 0 4 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram216_right : Option (Grid 12) := box19941_14_gram216_rightRows.map Grid.ofRows
private theorem box19941_14_gram216_right_eq : splitChild? row19941Orientation.signs box19941_14_gram215_left 0 0 4 11 (67499614214712) true = box19941_14_gram216_right := by decide +kernel

private def box19941_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram216_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_14_gram217_run0 : Option (Grid 12) := box19941_14_gram217_run0Rows.map Grid.ofRows
private theorem box19941_14_gram217_run0_eq : (box19941_14_gram216_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_14_gram217_run0 := by decide +kernel

private theorem box19941_14_gram217_run : box19941_14_gram216_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_14_gram217_run0 :=
  box19941_14_gram217_run0_eq

private def box19941_14_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram217_run0 0 0 1 11 (147986149317509) false).map Grid.toRows)
private def box19941_14_gram217_left : Option (Grid 12) := box19941_14_gram217_leftRows.map Grid.ofRows
private theorem box19941_14_gram217_left_eq : splitChild? row19941Orientation.signs box19941_14_gram217_run0 0 0 1 11 (147986149317509) false = box19941_14_gram217_left := by decide +kernel

private def box19941_14_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram217_run0 0 0 1 11 (147986149317509) true).map Grid.toRows)
private def box19941_14_gram217_right : Option (Grid 12) := box19941_14_gram217_rightRows.map Grid.ofRows
private theorem box19941_14_gram217_right_eq : splitChild? row19941Orientation.signs box19941_14_gram217_run0 0 0 1 11 (147986149317509) true = box19941_14_gram217_right := by decide +kernel

private def box19941_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram217_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251))).map Grid.toRows)
private def box19941_14_gram218_run0 : Option (Grid 12) := box19941_14_gram218_run0Rows.map Grid.ofRows
private theorem box19941_14_gram218_run0_eq : (box19941_14_gram217_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251)) = box19941_14_gram218_run0 := by decide +kernel

private theorem box19941_14_gram218_run : box19941_14_gram217_left.bind (run row19941Orientation.signs 5 0xa341a2b5a5b143b1b251) = box19941_14_gram218_run0 :=
  box19941_14_gram218_run0_eq

private def box19941_14_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram218_run0 0 0 3 11 (-104622547365927) false).map Grid.toRows)
private def box19941_14_gram218_left : Option (Grid 12) := box19941_14_gram218_leftRows.map Grid.ofRows
private theorem box19941_14_gram218_left_eq : splitChild? row19941Orientation.signs box19941_14_gram218_run0 0 0 3 11 (-104622547365927) false = box19941_14_gram218_left := by decide +kernel

private def box19941_14_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram218_run0 0 0 3 11 (-104622547365927) true).map Grid.toRows)
private def box19941_14_gram218_right : Option (Grid 12) := box19941_14_gram218_rightRows.map Grid.ofRows
private theorem box19941_14_gram218_right_eq : splitChild? row19941Orientation.signs box19941_14_gram218_run0 0 0 3 11 (-104622547365927) true = box19941_14_gram218_right := by decide +kernel

private def box19941_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram218_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram219_run0 : Option (Grid 12) := box19941_14_gram219_run0Rows.map Grid.ofRows
private theorem box19941_14_gram219_run0_eq : (box19941_14_gram218_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram219_run0 := by decide +kernel

private theorem box19941_14_gram219_run : box19941_14_gram218_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram219_run0 :=
  box19941_14_gram219_run0_eq

def box19941_14_gram219 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram219_checked : box19941_14_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram219_run (by decide +kernel)

private def box19941_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram218_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253))).map Grid.toRows)
private def box19941_14_gram220_run0 : Option (Grid 12) := box19941_14_gram220_run0Rows.map Grid.ofRows
private theorem box19941_14_gram220_run0_eq : (box19941_14_gram218_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253)) = box19941_14_gram220_run0 := by decide +kernel

private theorem box19941_14_gram220_run : box19941_14_gram218_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253) = box19941_14_gram220_run0 :=
  box19941_14_gram220_run0_eq

private def box19941_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram220_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram220_left : Option (Grid 12) := box19941_14_gram220_leftRows.map Grid.ofRows
private theorem box19941_14_gram220_left_eq : splitChild? row19941Orientation.signs box19941_14_gram220_run0 0 0 4 11 (44323107843746) false = box19941_14_gram220_left := by decide +kernel

private def box19941_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram220_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram220_right : Option (Grid 12) := box19941_14_gram220_rightRows.map Grid.ofRows
private theorem box19941_14_gram220_right_eq : splitChild? row19941Orientation.signs box19941_14_gram220_run0 0 0 4 11 (44323107843746) true = box19941_14_gram220_right := by decide +kernel

private def box19941_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram220_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_14_gram221_run0 : Option (Grid 12) := box19941_14_gram221_run0Rows.map Grid.ofRows
private theorem box19941_14_gram221_run0_eq : (box19941_14_gram220_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_14_gram221_run0 := by decide +kernel

private theorem box19941_14_gram221_run : box19941_14_gram220_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_14_gram221_run0 :=
  box19941_14_gram221_run0_eq

def box19941_14_gram221 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_14_gram221_checked : box19941_14_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram220_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram221_run (by decide +kernel)

private def box19941_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram220_right.bind (run row19941Orientation.signs 1 0xb041))).map Grid.toRows)
private def box19941_14_gram222_run0 : Option (Grid 12) := box19941_14_gram222_run0Rows.map Grid.ofRows
private theorem box19941_14_gram222_run0_eq : (box19941_14_gram220_right.bind (run row19941Orientation.signs 1 0xb041)) = box19941_14_gram222_run0 := by decide +kernel

private theorem box19941_14_gram222_run : box19941_14_gram220_right.bind (run row19941Orientation.signs 1 0xb041) = box19941_14_gram222_run0 :=
  box19941_14_gram222_run0_eq

private def box19941_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram222_run0 0 0 1 11 (130919388137076) false).map Grid.toRows)
private def box19941_14_gram222_left : Option (Grid 12) := box19941_14_gram222_leftRows.map Grid.ofRows
private theorem box19941_14_gram222_left_eq : splitChild? row19941Orientation.signs box19941_14_gram222_run0 0 0 1 11 (130919388137076) false = box19941_14_gram222_left := by decide +kernel

private def box19941_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram222_run0 0 0 1 11 (130919388137076) true).map Grid.toRows)
private def box19941_14_gram222_right : Option (Grid 12) := box19941_14_gram222_rightRows.map Grid.ofRows
private theorem box19941_14_gram222_right_eq : splitChild? row19941Orientation.signs box19941_14_gram222_run0 0 0 1 11 (130919388137076) true = box19941_14_gram222_right := by decide +kernel

private def box19941_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram222_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b474536052435150b454b1b051b731))).map Grid.toRows)
private def box19941_14_gram223_run0 : Option (Grid 12) := box19941_14_gram223_run0Rows.map Grid.ofRows
private theorem box19941_14_gram223_run0_eq : (box19941_14_gram222_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b474536052435150b454b1b051b731)) = box19941_14_gram223_run0 := by decide +kernel

private theorem box19941_14_gram223_run : box19941_14_gram222_left.bind (run row19941Orientation.signs 13 0xa65374536532a341632075b474536052435150b454b1b051b731) = box19941_14_gram223_run0 :=
  box19941_14_gram223_run0_eq

private def box19941_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram223_run0 0 0 3 11 (-92730097814167) false).map Grid.toRows)
private def box19941_14_gram223_left : Option (Grid 12) := box19941_14_gram223_leftRows.map Grid.ofRows
private theorem box19941_14_gram223_left_eq : splitChild? row19941Orientation.signs box19941_14_gram223_run0 0 0 3 11 (-92730097814167) false = box19941_14_gram223_left := by decide +kernel

private def box19941_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram223_run0 0 0 3 11 (-92730097814167) true).map Grid.toRows)
private def box19941_14_gram223_right : Option (Grid 12) := box19941_14_gram223_rightRows.map Grid.ofRows
private theorem box19941_14_gram223_right_eq : splitChild? row19941Orientation.signs box19941_14_gram223_run0 0 0 3 11 (-92730097814167) true = box19941_14_gram223_right := by decide +kernel

private def box19941_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram223_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram224_run0 : Option (Grid 12) := box19941_14_gram224_run0Rows.map Grid.ofRows
private theorem box19941_14_gram224_run0_eq : (box19941_14_gram223_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram224_run0 := by decide +kernel

private theorem box19941_14_gram224_run : box19941_14_gram223_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram224_run0 :=
  box19941_14_gram224_run0_eq

def box19941_14_gram224 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram224_checked : box19941_14_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram223_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram224_run (by decide +kernel)

private def box19941_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram223_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3))).map Grid.toRows)
private def box19941_14_gram225_run0 : Option (Grid 12) := box19941_14_gram225_run0Rows.map Grid.ofRows
private theorem box19941_14_gram225_run0_eq : (box19941_14_gram223_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3)) = box19941_14_gram225_run0 := by decide +kernel

private theorem box19941_14_gram225_run : box19941_14_gram223_right.bind (run row19941Orientation.signs 5 0x5362635265a775b4a5b3) = box19941_14_gram225_run0 :=
  box19941_14_gram225_run0_eq

def box19941_14_gram225 : Tree 12 := .close 5 0x5362635265a775b4a5b3
private theorem box19941_14_gram225_checked : box19941_14_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram225_run (by decide +kernel)

def box19941_14_gram223 : Tree 12 := .split 13 0xa65374536532a341632075b474536052435150b454b1b051b731 3 11 (-92730097814167) box19941_14_gram224 box19941_14_gram225
private theorem box19941_14_gram223_checked : box19941_14_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram223_run box19941_14_gram223_left_eq box19941_14_gram223_right_eq box19941_14_gram224_checked box19941_14_gram225_checked

private def box19941_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram222_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram226_run0 : Option (Grid 12) := box19941_14_gram226_run0Rows.map Grid.ofRows
private theorem box19941_14_gram226_run0_eq : (box19941_14_gram222_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram226_run0 := by decide +kernel

private theorem box19941_14_gram226_run : box19941_14_gram222_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram226_run0 :=
  box19941_14_gram226_run0_eq

def box19941_14_gram226 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram226_checked : box19941_14_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram222_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram226_run (by decide +kernel)

def box19941_14_gram222 : Tree 12 := .split 1 0xb041 1 11 (130919388137076) box19941_14_gram223 box19941_14_gram226
private theorem box19941_14_gram222_checked : box19941_14_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram220_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram222_run box19941_14_gram222_left_eq box19941_14_gram222_right_eq box19941_14_gram223_checked box19941_14_gram226_checked

def box19941_14_gram220 : Tree 12 := .split 4 0xa5b3a532a2b3b253 4 11 (44323107843746) box19941_14_gram221 box19941_14_gram222
private theorem box19941_14_gram220_checked : box19941_14_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram220_run box19941_14_gram220_left_eq box19941_14_gram220_right_eq box19941_14_gram221_checked box19941_14_gram222_checked

def box19941_14_gram218 : Tree 12 := .split 5 0xa341a2b5a5b143b1b251 3 11 (-104622547365927) box19941_14_gram219 box19941_14_gram220
private theorem box19941_14_gram218_checked : box19941_14_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram218_run box19941_14_gram218_left_eq box19941_14_gram218_right_eq box19941_14_gram219_checked box19941_14_gram220_checked

private def box19941_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram217_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram227_run0 : Option (Grid 12) := box19941_14_gram227_run0Rows.map Grid.ofRows
private theorem box19941_14_gram227_run0_eq : (box19941_14_gram217_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram227_run0 := by decide +kernel

private theorem box19941_14_gram227_run : box19941_14_gram217_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram227_run0 :=
  box19941_14_gram227_run0_eq

def box19941_14_gram227 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram227_checked : box19941_14_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram227_run (by decide +kernel)

def box19941_14_gram217 : Tree 12 := .split 1 0xa1b4 1 11 (147986149317509) box19941_14_gram218 box19941_14_gram227
private theorem box19941_14_gram217_checked : box19941_14_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram217_run box19941_14_gram217_left_eq box19941_14_gram217_right_eq box19941_14_gram218_checked box19941_14_gram227_checked

private def box19941_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram216_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_14_gram228_run0 : Option (Grid 12) := box19941_14_gram228_run0Rows.map Grid.ofRows
private theorem box19941_14_gram228_run0_eq : (box19941_14_gram216_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_14_gram228_run0 := by decide +kernel

private theorem box19941_14_gram228_run : box19941_14_gram216_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_14_gram228_run0 :=
  box19941_14_gram228_run0_eq

private def box19941_14_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram228_run0 0 0 1 11 (146231325911431) false).map Grid.toRows)
private def box19941_14_gram228_left : Option (Grid 12) := box19941_14_gram228_leftRows.map Grid.ofRows
private theorem box19941_14_gram228_left_eq : splitChild? row19941Orientation.signs box19941_14_gram228_run0 0 0 1 11 (146231325911431) false = box19941_14_gram228_left := by decide +kernel

private def box19941_14_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram228_run0 0 0 1 11 (146231325911431) true).map Grid.toRows)
private def box19941_14_gram228_right : Option (Grid 12) := box19941_14_gram228_rightRows.map Grid.ofRows
private theorem box19941_14_gram228_right_eq : splitChild? row19941Orientation.signs box19941_14_gram228_run0 0 0 1 11 (146231325911431) true = box19941_14_gram228_right := by decide +kernel

private def box19941_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram228_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_14_gram229_run0 : Option (Grid 12) := box19941_14_gram229_run0Rows.map Grid.ofRows
private theorem box19941_14_gram229_run0_eq : (box19941_14_gram228_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_14_gram229_run0 := by decide +kernel

private theorem box19941_14_gram229_run : box19941_14_gram228_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_14_gram229_run0 :=
  box19941_14_gram229_run0_eq

private def box19941_14_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram229_run0 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram229_left : Option (Grid 12) := box19941_14_gram229_leftRows.map Grid.ofRows
private theorem box19941_14_gram229_left_eq : splitChild? row19941Orientation.signs box19941_14_gram229_run0 0 0 4 11 (90676120585678) false = box19941_14_gram229_left := by decide +kernel

private def box19941_14_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram229_run0 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram229_right : Option (Grid 12) := box19941_14_gram229_rightRows.map Grid.ofRows
private theorem box19941_14_gram229_right_eq : splitChild? row19941Orientation.signs box19941_14_gram229_run0 0 0 4 11 (90676120585678) true = box19941_14_gram229_right := by decide +kernel

private def box19941_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram229_left.bind (run row19941Orientation.signs 2 0x75b470b4))).map Grid.toRows)
private def box19941_14_gram230_run0 : Option (Grid 12) := box19941_14_gram230_run0Rows.map Grid.ofRows
private theorem box19941_14_gram230_run0_eq : (box19941_14_gram229_left.bind (run row19941Orientation.signs 2 0x75b470b4)) = box19941_14_gram230_run0 := by decide +kernel

private theorem box19941_14_gram230_run : box19941_14_gram229_left.bind (run row19941Orientation.signs 2 0x75b470b4) = box19941_14_gram230_run0 :=
  box19941_14_gram230_run0_eq

private def box19941_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram230_run0 0 0 1 11 (130041976434037) false).map Grid.toRows)
private def box19941_14_gram230_left : Option (Grid 12) := box19941_14_gram230_leftRows.map Grid.ofRows
private theorem box19941_14_gram230_left_eq : splitChild? row19941Orientation.signs box19941_14_gram230_run0 0 0 1 11 (130041976434037) false = box19941_14_gram230_left := by decide +kernel

private def box19941_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram230_run0 0 0 1 11 (130041976434037) true).map Grid.toRows)
private def box19941_14_gram230_right : Option (Grid 12) := box19941_14_gram230_rightRows.map Grid.ofRows
private theorem box19941_14_gram230_right_eq : splitChild? row19941Orientation.signs box19941_14_gram230_run0 0 0 1 11 (130041976434037) true = box19941_14_gram230_right := by decide +kernel

private def box19941_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram230_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b34174baa276637575b4b754653274ba43ba637575b4b754a2b3a653b25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341))).map Grid.toRows)
private def box19941_14_gram231_run0 : Option (Grid 12) := box19941_14_gram231_run0Rows.map Grid.ofRows
private theorem box19941_14_gram231_run0_eq : (box19941_14_gram230_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b34174baa276637575b4b754653274ba43ba637575b4b754a2b3a653b25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341)) = box19941_14_gram231_run0 := by decide +kernel

private def box19941_14_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram231_run0.bind (run row19941Orientation.signs 17 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b341))).map Grid.toRows)
private def box19941_14_gram231_run32 : Option (Grid 12) := box19941_14_gram231_run32Rows.map Grid.ofRows
private theorem box19941_14_gram231_run32_eq : (box19941_14_gram231_run0.bind (run row19941Orientation.signs 17 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b341)) = box19941_14_gram231_run32 := by decide +kernel

private theorem box19941_14_gram231_run : box19941_14_gram230_left.bind (run row19941Orientation.signs 49 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b34174baa276637575b4b754653274ba43ba637575b4b754a2b3a653b25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341) = box19941_14_gram231_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b34174baa276637575b4b754653274ba43ba637575b4b754a2b3a653b25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341 box19941_14_gram231_run0_eq (box19941_14_gram231_run32_eq)

def box19941_14_gram231 : Tree 12 := .close 49 0x306263526052503150212130321065a7a5b32153536265a7637575b4a6326532b34174baa276637575b4b754653274ba43ba637575b4b754a2b3a653b25372536532a341632074ba75b4b754605250b1435174baa5b475b4a1b4b754b07354b1b341
private theorem box19941_14_gram231_checked : box19941_14_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram231_run (by decide +kernel)

private def box19941_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram230_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram232_run0 : Option (Grid 12) := box19941_14_gram232_run0Rows.map Grid.ofRows
private theorem box19941_14_gram232_run0_eq : (box19941_14_gram230_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram232_run0 := by decide +kernel

private theorem box19941_14_gram232_run : box19941_14_gram230_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram232_run0 :=
  box19941_14_gram232_run0_eq

def box19941_14_gram232 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram232_checked : box19941_14_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram232_run (by decide +kernel)

def box19941_14_gram230 : Tree 12 := .split 2 0x75b470b4 1 11 (130041976434037) box19941_14_gram231 box19941_14_gram232
private theorem box19941_14_gram230_checked : box19941_14_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram230_run box19941_14_gram230_left_eq box19941_14_gram230_right_eq box19941_14_gram231_checked box19941_14_gram232_checked

private def box19941_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram229_right.bind (run row19941Orientation.signs 21 0x74bab6a7a674b74164b074bab6a7b74174bab674a674b74174bab073b741b34174ba4351b74174ba70b4))).map Grid.toRows)
private def box19941_14_gram233_run0 : Option (Grid 12) := box19941_14_gram233_run0Rows.map Grid.ofRows
private theorem box19941_14_gram233_run0_eq : (box19941_14_gram229_right.bind (run row19941Orientation.signs 21 0x74bab6a7a674b74164b074bab6a7b74174bab674a674b74174bab073b741b34174ba4351b74174ba70b4)) = box19941_14_gram233_run0 := by decide +kernel

private theorem box19941_14_gram233_run : box19941_14_gram229_right.bind (run row19941Orientation.signs 21 0x74bab6a7a674b74164b074bab6a7b74174bab674a674b74174bab073b741b34174ba4351b74174ba70b4) = box19941_14_gram233_run0 :=
  box19941_14_gram233_run0_eq

private def box19941_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram233_run0 0 0 1 11 (130041976434037) false).map Grid.toRows)
private def box19941_14_gram233_left : Option (Grid 12) := box19941_14_gram233_leftRows.map Grid.ofRows
private theorem box19941_14_gram233_left_eq : splitChild? row19941Orientation.signs box19941_14_gram233_run0 0 0 1 11 (130041976434037) false = box19941_14_gram233_left := by decide +kernel

private def box19941_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram233_run0 0 0 1 11 (130041976434037) true).map Grid.toRows)
private def box19941_14_gram233_right : Option (Grid 12) := box19941_14_gram233_rightRows.map Grid.ofRows
private theorem box19941_14_gram233_right_eq : splitChild? row19941Orientation.signs box19941_14_gram233_run0 0 0 1 11 (130041976434037) true = box19941_14_gram233_right := by decide +kernel

private def box19941_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram233_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4a67465b264b154b1b671b741))).map Grid.toRows)
private def box19941_14_gram234_run0 : Option (Grid 12) := box19941_14_gram234_run0Rows.map Grid.ofRows
private theorem box19941_14_gram234_run0_eq : (box19941_14_gram233_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4a67465b264b154b1b671b741)) = box19941_14_gram234_run0 := by decide +kernel

private theorem box19941_14_gram234_run : box19941_14_gram233_left.bind (run row19941Orientation.signs 13 0x53626352653263b865a7a5b475b4a67465b264b154b1b671b741) = box19941_14_gram234_run0 :=
  box19941_14_gram234_run0_eq

def box19941_14_gram234 : Tree 12 := .close 13 0x53626352653263b865a7a5b475b4a67465b264b154b1b671b741
private theorem box19941_14_gram234_checked : box19941_14_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram233_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram234_run (by decide +kernel)

private def box19941_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram233_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram235_run0 : Option (Grid 12) := box19941_14_gram235_run0Rows.map Grid.ofRows
private theorem box19941_14_gram235_run0_eq : (box19941_14_gram233_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram235_run0 := by decide +kernel

private theorem box19941_14_gram235_run : box19941_14_gram233_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram235_run0 :=
  box19941_14_gram235_run0_eq

def box19941_14_gram235 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram235_checked : box19941_14_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram233_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram235_run (by decide +kernel)

def box19941_14_gram233 : Tree 12 := .split 21 0x74bab6a7a674b74164b074bab6a7b74174bab674a674b74174bab073b741b34174ba4351b74174ba70b4 1 11 (130041976434037) box19941_14_gram234 box19941_14_gram235
private theorem box19941_14_gram233_checked : box19941_14_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram229_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram233_run box19941_14_gram233_left_eq box19941_14_gram233_right_eq box19941_14_gram234_checked box19941_14_gram235_checked

def box19941_14_gram229 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (90676120585678) box19941_14_gram230 box19941_14_gram233
private theorem box19941_14_gram229_checked : box19941_14_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram229_run box19941_14_gram229_left_eq box19941_14_gram229_right_eq box19941_14_gram230_checked box19941_14_gram233_checked

private def box19941_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram228_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram236_run0 : Option (Grid 12) := box19941_14_gram236_run0Rows.map Grid.ofRows
private theorem box19941_14_gram236_run0_eq : (box19941_14_gram228_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram236_run0 := by decide +kernel

private theorem box19941_14_gram236_run : box19941_14_gram228_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram236_run0 :=
  box19941_14_gram236_run0_eq

def box19941_14_gram236 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram236_checked : box19941_14_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram236_run (by decide +kernel)

def box19941_14_gram228 : Tree 12 := .split 2 0xb251b153 1 11 (146231325911431) box19941_14_gram229 box19941_14_gram236
private theorem box19941_14_gram228_checked : box19941_14_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram228_run box19941_14_gram228_left_eq box19941_14_gram228_right_eq box19941_14_gram229_checked box19941_14_gram236_checked

def box19941_14_gram216 : Tree 12 := .split 0 0x0 4 11 (67499614214712) box19941_14_gram217 box19941_14_gram228
private theorem box19941_14_gram216_checked : box19941_14_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram216_run box19941_14_gram216_left_eq box19941_14_gram216_right_eq box19941_14_gram217_checked box19941_14_gram228_checked

private def box19941_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram215_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_14_gram237_run0 : Option (Grid 12) := box19941_14_gram237_run0Rows.map Grid.ofRows
private theorem box19941_14_gram237_run0_eq : (box19941_14_gram215_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_14_gram237_run0 := by decide +kernel

private theorem box19941_14_gram237_run : box19941_14_gram215_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_14_gram237_run0 :=
  box19941_14_gram237_run0_eq

private def box19941_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram237_run0 0 0 1 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram237_left : Option (Grid 12) := box19941_14_gram237_leftRows.map Grid.ofRows
private theorem box19941_14_gram237_left_eq : splitChild? row19941Orientation.signs box19941_14_gram237_run0 0 0 1 11 (160205639698576) false = box19941_14_gram237_left := by decide +kernel

private def box19941_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram237_run0 0 0 1 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram237_right : Option (Grid 12) := box19941_14_gram237_rightRows.map Grid.ofRows
private theorem box19941_14_gram237_right_eq : splitChild? row19941Orientation.signs box19941_14_gram237_run0 0 0 1 11 (160205639698576) true = box19941_14_gram237_right := by decide +kernel

private def box19941_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram237_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_14_gram238_run0 : Option (Grid 12) := box19941_14_gram238_run0Rows.map Grid.ofRows
private theorem box19941_14_gram238_run0_eq : (box19941_14_gram237_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_14_gram238_run0 := by decide +kernel

private theorem box19941_14_gram238_run : box19941_14_gram237_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_14_gram238_run0 :=
  box19941_14_gram238_run0_eq

private def box19941_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram238_run0 0 0 4 11 (67499614214712) false).map Grid.toRows)
private def box19941_14_gram238_left : Option (Grid 12) := box19941_14_gram238_leftRows.map Grid.ofRows
private theorem box19941_14_gram238_left_eq : splitChild? row19941Orientation.signs box19941_14_gram238_run0 0 0 4 11 (67499614214712) false = box19941_14_gram238_left := by decide +kernel

private def box19941_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram238_run0 0 0 4 11 (67499614214712) true).map Grid.toRows)
private def box19941_14_gram238_right : Option (Grid 12) := box19941_14_gram238_rightRows.map Grid.ofRows
private theorem box19941_14_gram238_right_eq : splitChild? row19941Orientation.signs box19941_14_gram238_run0 0 0 4 11 (67499614214712) true = box19941_14_gram238_right := by decide +kernel

private def box19941_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram238_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a7a675637575b4b754a65360526532b04150414031632075ba54ba43bab4a574a5a5b475b4b754b054a5b3b7a374536052a3514351504154baa5b3a5b1a34143b5a1b454b1))).map Grid.toRows)
private def box19941_14_gram239_run0 : Option (Grid 12) := box19941_14_gram239_run0Rows.map Grid.ofRows
private theorem box19941_14_gram239_run0_eq : (box19941_14_gram238_left.bind (run row19941Orientation.signs 32 0x653263b0b630b6a765a7a675637575b4b754a65360526532b04150414031632075ba54ba43bab4a574a5a5b475b4b754b054a5b3b7a374536052a3514351504154baa5b3a5b1a34143b5a1b454b1)) = box19941_14_gram239_run0 := by decide +kernel

private def box19941_14_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram239_run0.bind (run row19941Orientation.signs 7 0x653263b0b630b6a765a7a6756375))).map Grid.toRows)
private def box19941_14_gram239_run32 : Option (Grid 12) := box19941_14_gram239_run32Rows.map Grid.ofRows
private theorem box19941_14_gram239_run32_eq : (box19941_14_gram239_run0.bind (run row19941Orientation.signs 7 0x653263b0b630b6a765a7a6756375)) = box19941_14_gram239_run32 := by decide +kernel

private theorem box19941_14_gram239_run : box19941_14_gram238_left.bind (run row19941Orientation.signs 39 0x653263b0b630b6a765a7a675637575b4b754a65360526532b04150414031632075ba54ba43bab4a574a5a5b475b4b754b054a5b3b7a374536052a3514351504154baa5b3a5b1a34143b5a1b454b1) = box19941_14_gram239_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x653263b0b630b6a765a7a675637575b4b754a65360526532b04150414031632075ba54ba43bab4a574a5a5b475b4b754b054a5b3b7a374536052a3514351504154baa5b3a5b1a34143b5a1b454b1 box19941_14_gram239_run0_eq (box19941_14_gram239_run32_eq)

def box19941_14_gram239 : Tree 12 := .close 39 0x653263b0b630b6a765a7a675637575b4b754a65360526532b04150414031632075ba54ba43bab4a574a5a5b475b4b754b054a5b3b7a374536052a3514351504154baa5b3a5b1a34143b5a1b454b1
private theorem box19941_14_gram239_checked : box19941_14_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram239_run (by decide +kernel)

private def box19941_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram238_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_14_gram240_run0 : Option (Grid 12) := box19941_14_gram240_run0Rows.map Grid.ofRows
private theorem box19941_14_gram240_run0_eq : (box19941_14_gram238_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_14_gram240_run0 := by decide +kernel

private theorem box19941_14_gram240_run : box19941_14_gram238_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_14_gram240_run0 :=
  box19941_14_gram240_run0_eq

private def box19941_14_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram240_run0 0 0 3 11 (-50992124867593) false).map Grid.toRows)
private def box19941_14_gram240_left : Option (Grid 12) := box19941_14_gram240_leftRows.map Grid.ofRows
private theorem box19941_14_gram240_left_eq : splitChild? row19941Orientation.signs box19941_14_gram240_run0 0 0 3 11 (-50992124867593) false = box19941_14_gram240_left := by decide +kernel

private def box19941_14_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram240_run0 0 0 3 11 (-50992124867593) true).map Grid.toRows)
private def box19941_14_gram240_right : Option (Grid 12) := box19941_14_gram240_rightRows.map Grid.ofRows
private theorem box19941_14_gram240_right_eq : splitChild? row19941Orientation.signs box19941_14_gram240_run0 0 0 3 11 (-50992124867593) true = box19941_14_gram240_right := by decide +kernel

private def box19941_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram240_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_14_gram241_run0 : Option (Grid 12) := box19941_14_gram241_run0Rows.map Grid.ofRows
private theorem box19941_14_gram241_run0_eq : (box19941_14_gram240_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_14_gram241_run0 := by decide +kernel

private theorem box19941_14_gram241_run : box19941_14_gram240_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_14_gram241_run0 :=
  box19941_14_gram241_run0_eq

private def box19941_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram241_run0 0 0 1 11 (137029133327610) false).map Grid.toRows)
private def box19941_14_gram241_left : Option (Grid 12) := box19941_14_gram241_leftRows.map Grid.ofRows
private theorem box19941_14_gram241_left_eq : splitChild? row19941Orientation.signs box19941_14_gram241_run0 0 0 1 11 (137029133327610) false = box19941_14_gram241_left := by decide +kernel

private def box19941_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram241_run0 0 0 1 11 (137029133327610) true).map Grid.toRows)
private def box19941_14_gram241_right : Option (Grid 12) := box19941_14_gram241_rightRows.map Grid.ofRows
private theorem box19941_14_gram241_right_eq : splitChild? row19941Orientation.signs box19941_14_gram241_run0 0 0 1 11 (137029133327610) true = box19941_14_gram241_right := by decide +kernel

private def box19941_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram241_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3b253b7302130321074ba21b5a37575b470b4a5b3b253b730321070b4a3542130321074ba21b5b730b2537081435181b02130321021b5a5b487b354b1b051b721))).map Grid.toRows)
private def box19941_14_gram242_run0 : Option (Grid 12) := box19941_14_gram242_run0Rows.map Grid.ofRows
private theorem box19941_14_gram242_run0_eq : (box19941_14_gram241_left.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3b253b7302130321074ba21b5a37575b470b4a5b3b253b730321070b4a3542130321074ba21b5b730b2537081435181b02130321021b5a5b487b354b1b051b721)) = box19941_14_gram242_run0 := by decide +kernel

private def box19941_14_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram242_run0.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3))).map Grid.toRows)
private def box19941_14_gram242_run32 : Option (Grid 12) := box19941_14_gram242_run32Rows.map Grid.ofRows
private theorem box19941_14_gram242_run32_eq : (box19941_14_gram242_run0.bind (run row19941Orientation.signs 32 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3)) = box19941_14_gram242_run32 := by decide +kernel

private def box19941_14_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram242_run32.bind (run row19941Orientation.signs 5 0x30626352605250315021))).map Grid.toRows)
private def box19941_14_gram242_run64 : Option (Grid 12) := box19941_14_gram242_run64Rows.map Grid.ofRows
private theorem box19941_14_gram242_run64_eq : (box19941_14_gram242_run32.bind (run row19941Orientation.signs 5 0x30626352605250315021)) = box19941_14_gram242_run64 := by decide +kernel

private theorem box19941_14_gram242_run : box19941_14_gram241_left.bind (run row19941Orientation.signs 69 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3b253b7302130321074ba21b5a37575b470b4a5b3b253b730321070b4a3542130321074ba21b5b730b2537081435181b02130321021b5a5b487b354b1b051b721) = box19941_14_gram242_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3b253b7302130321074ba21b5a37575b470b4a5b3b253b730321070b4a3542130321074ba21b5b730b2537081435181b02130321021b5a5b487b354b1b051b721 box19941_14_gram242_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3 box19941_14_gram242_run32_eq (box19941_14_gram242_run64_eq))

def box19941_14_gram242 : Tree 12 := .close 69 0x306263526052503150212130321065a7a5b3a6532153536265a7a37575b4a5b3a65365326320321074ba21b5a37575b4a5b3b25360525021b7302130321074ba21b5a37575b470b4a5b3b253b7302130321074ba21b5a37575b470b4a5b3b253b730321070b4a3542130321074ba21b5b730b2537081435181b02130321021b5a5b487b354b1b051b721
private theorem box19941_14_gram242_checked : box19941_14_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram241_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram242_run (by decide +kernel)

private def box19941_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram241_right.bind (run row19941Orientation.signs 7 0x75b44351754174ba54b1b051b731))).map Grid.toRows)
private def box19941_14_gram243_run0 : Option (Grid 12) := box19941_14_gram243_run0Rows.map Grid.ofRows
private theorem box19941_14_gram243_run0_eq : (box19941_14_gram241_right.bind (run row19941Orientation.signs 7 0x75b44351754174ba54b1b051b731)) = box19941_14_gram243_run0 := by decide +kernel

private theorem box19941_14_gram243_run : box19941_14_gram241_right.bind (run row19941Orientation.signs 7 0x75b44351754174ba54b1b051b731) = box19941_14_gram243_run0 :=
  box19941_14_gram243_run0_eq

private def box19941_14_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram243_run0 0 0 4 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram243_left : Option (Grid 12) := box19941_14_gram243_leftRows.map Grid.ofRows
private theorem box19941_14_gram243_left_eq : splitChild? row19941Orientation.signs box19941_14_gram243_run0 0 0 4 11 (90676120585678) false = box19941_14_gram243_left := by decide +kernel

private def box19941_14_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram243_run0 0 0 4 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram243_right : Option (Grid 12) := box19941_14_gram243_rightRows.map Grid.ofRows
private theorem box19941_14_gram243_right_eq : splitChild? row19941Orientation.signs box19941_14_gram243_run0 0 0 4 11 (90676120585678) true = box19941_14_gram243_right := by decide +kernel

private def box19941_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram243_left.bind (run row19941Orientation.signs 32 0x653263b0b630b620b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652074ba43baa5b4a1b450b4b75454b1b041))).map Grid.toRows)
private def box19941_14_gram244_run0 : Option (Grid 12) := box19941_14_gram244_run0Rows.map Grid.ofRows
private theorem box19941_14_gram244_run0_eq : (box19941_14_gram243_left.bind (run row19941Orientation.signs 32 0x653263b0b630b620b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652074ba43baa5b4a1b450b4b75454b1b041)) = box19941_14_gram244_run0 := by decide +kernel

private def box19941_14_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram244_run0.bind (run row19941Orientation.signs 2 0x653263b0))).map Grid.toRows)
private def box19941_14_gram244_run32 : Option (Grid 12) := box19941_14_gram244_run32Rows.map Grid.ofRows
private theorem box19941_14_gram244_run32_eq : (box19941_14_gram244_run0.bind (run row19941Orientation.signs 2 0x653263b0)) = box19941_14_gram244_run32 := by decide +kernel

private theorem box19941_14_gram244_run : box19941_14_gram243_left.bind (run row19941Orientation.signs 34 0x653263b0b630b620b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652074ba43baa5b4a1b450b4b75454b1b041) = box19941_14_gram244_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x653263b0b630b620b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652074ba43baa5b4a1b450b4b75454b1b041 box19941_14_gram244_run0_eq (box19941_14_gram244_run32_eq)

def box19941_14_gram244 : Tree 12 := .close 34 0x653263b0b630b620b6a765a763a7a67575b4b754b7a3a65360526532a351632074a575b450b4b754a5b36052a341b0414031652074ba43baa5b4a1b450b4b75454b1b041
private theorem box19941_14_gram244_checked : box19941_14_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram244_run (by decide +kernel)

private def box19941_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram243_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a6536532632074bab754a354a5b360524351b3415041403174ba43baa35454b1b341))).map Grid.toRows)
private def box19941_14_gram245_run0 : Option (Grid 12) := box19941_14_gram245_run0Rows.map Grid.ofRows
private theorem box19941_14_gram245_run0_eq : (box19941_14_gram243_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a6536532632074bab754a354a5b360524351b3415041403174ba43baa35454b1b341)) = box19941_14_gram245_run0 := by decide +kernel

private theorem box19941_14_gram245_run : box19941_14_gram243_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a6536532632074bab754a354a5b360524351b3415041403174ba43baa35454b1b341) = box19941_14_gram245_run0 :=
  box19941_14_gram245_run0_eq

def box19941_14_gram245 : Tree 12 := .close 23 0x30626352605265a775b4a5b3a6536532632074bab754a354a5b360524351b3415041403174ba43baa35454b1b341
private theorem box19941_14_gram245_checked : box19941_14_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram245_run (by decide +kernel)

def box19941_14_gram243 : Tree 12 := .split 7 0x75b44351754174ba54b1b051b731 4 11 (90676120585678) box19941_14_gram244 box19941_14_gram245
private theorem box19941_14_gram243_checked : box19941_14_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram241_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram243_run box19941_14_gram243_left_eq box19941_14_gram243_right_eq box19941_14_gram244_checked box19941_14_gram245_checked

def box19941_14_gram241 : Tree 12 := .split 1 0xb253 1 11 (137029133327610) box19941_14_gram242 box19941_14_gram243
private theorem box19941_14_gram241_checked : box19941_14_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram241_run box19941_14_gram241_left_eq box19941_14_gram241_right_eq box19941_14_gram242_checked box19941_14_gram243_checked

private def box19941_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram240_right.bind (run row19941Orientation.signs 25 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b043ba43b5a5b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_14_gram246_run0 : Option (Grid 12) := box19941_14_gram246_run0Rows.map Grid.ofRows
private theorem box19941_14_gram246_run0_eq : (box19941_14_gram240_right.bind (run row19941Orientation.signs 25 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b043ba43b5a5b3b683b083b253a34143b0)) = box19941_14_gram246_run0 := by decide +kernel

private theorem box19941_14_gram246_run : box19941_14_gram240_right.bind (run row19941Orientation.signs 25 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b043ba43b5a5b3b683b083b253a34143b0) = box19941_14_gram246_run0 :=
  box19941_14_gram246_run0_eq

def box19941_14_gram246 : Tree 12 := .close 25 0xa076a054a5b354b360b37063a65363b260b25362b65265326032a051a341403132b043ba43b5a5b3b683b083b253a34143b0
private theorem box19941_14_gram246_checked : box19941_14_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram240_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram246_run (by decide +kernel)

def box19941_14_gram240 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-50992124867593) box19941_14_gram241 box19941_14_gram246
private theorem box19941_14_gram240_checked : box19941_14_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram238_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram240_run box19941_14_gram240_left_eq box19941_14_gram240_right_eq box19941_14_gram241_checked box19941_14_gram246_checked

def box19941_14_gram238 : Tree 12 := .split 1 0xb051 4 11 (67499614214712) box19941_14_gram239 box19941_14_gram240
private theorem box19941_14_gram238_checked : box19941_14_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram238_run box19941_14_gram238_left_eq box19941_14_gram238_right_eq box19941_14_gram239_checked box19941_14_gram240_checked

private def box19941_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram237_right.bind (run row19941Orientation.signs 13 0x653263206052b73050b4b081708181b354b1b451b351b051b731))).map Grid.toRows)
private def box19941_14_gram247_run0 : Option (Grid 12) := box19941_14_gram247_run0Rows.map Grid.ofRows
private theorem box19941_14_gram247_run0_eq : (box19941_14_gram237_right.bind (run row19941Orientation.signs 13 0x653263206052b73050b4b081708181b354b1b451b351b051b731)) = box19941_14_gram247_run0 := by decide +kernel

private theorem box19941_14_gram247_run : box19941_14_gram237_right.bind (run row19941Orientation.signs 13 0x653263206052b73050b4b081708181b354b1b451b351b051b731) = box19941_14_gram247_run0 :=
  box19941_14_gram247_run0_eq

private def box19941_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram247_run0 0 0 4 11 (86627800695451) false).map Grid.toRows)
private def box19941_14_gram247_left : Option (Grid 12) := box19941_14_gram247_leftRows.map Grid.ofRows
private theorem box19941_14_gram247_left_eq : splitChild? row19941Orientation.signs box19941_14_gram247_run0 0 0 4 11 (86627800695451) false = box19941_14_gram247_left := by decide +kernel

private def box19941_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram247_run0 0 0 4 11 (86627800695451) true).map Grid.toRows)
private def box19941_14_gram247_right : Option (Grid 12) := box19941_14_gram247_rightRows.map Grid.ofRows
private theorem box19941_14_gram247_right_eq : splitChild? row19941Orientation.signs box19941_14_gram247_run0 0 0 4 11 (86627800695451) true = box19941_14_gram247_right := by decide +kernel

private def box19941_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram247_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4))).map Grid.toRows)
private def box19941_14_gram248_run0 : Option (Grid 12) := box19941_14_gram248_run0Rows.map Grid.ofRows
private theorem box19941_14_gram248_run0_eq : (box19941_14_gram247_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4)) = box19941_14_gram248_run0 := by decide +kernel

private theorem box19941_14_gram248_run : box19941_14_gram247_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4) = box19941_14_gram248_run0 :=
  box19941_14_gram248_run0_eq

def box19941_14_gram248 : Tree 12 := .close 7 0xa5b3b341a341a53143ba43b5a1b4
private theorem box19941_14_gram248_checked : box19941_14_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram247_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram248_run (by decide +kernel)

private def box19941_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram247_right.bind (run row19941Orientation.signs 32 0xb630b620b6a763a763a5a67575b4b754b054a5b3b7a3a653b25360526532b081a351b3414031632074ba43ba43b550b475a4b754a5b381b360527541b341a341403174ba43ba43b5a5b4a1b450b454b1b341))).map Grid.toRows)
private def box19941_14_gram249_run0 : Option (Grid 12) := box19941_14_gram249_run0Rows.map Grid.ofRows
private theorem box19941_14_gram249_run0_eq : (box19941_14_gram247_right.bind (run row19941Orientation.signs 32 0xb630b620b6a763a763a5a67575b4b754b054a5b3b7a3a653b25360526532b081a351b3414031632074ba43ba43b550b475a4b754a5b381b360527541b341a341403174ba43ba43b5a5b4a1b450b454b1b341)) = box19941_14_gram249_run0 := by decide +kernel

private def box19941_14_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram249_run0.bind (run row19941Orientation.signs 9 0xb630b620b6a763a763a5a67575b4b754b054))).map Grid.toRows)
private def box19941_14_gram249_run32 : Option (Grid 12) := box19941_14_gram249_run32Rows.map Grid.ofRows
private theorem box19941_14_gram249_run32_eq : (box19941_14_gram249_run0.bind (run row19941Orientation.signs 9 0xb630b620b6a763a763a5a67575b4b754b054)) = box19941_14_gram249_run32 := by decide +kernel

private theorem box19941_14_gram249_run : box19941_14_gram247_right.bind (run row19941Orientation.signs 41 0xb630b620b6a763a763a5a67575b4b754b054a5b3b7a3a653b25360526532b081a351b3414031632074ba43ba43b550b475a4b754a5b381b360527541b341a341403174ba43ba43b5a5b4a1b450b454b1b341) = box19941_14_gram249_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb630b620b6a763a763a5a67575b4b754b054a5b3b7a3a653b25360526532b081a351b3414031632074ba43ba43b550b475a4b754a5b381b360527541b341a341403174ba43ba43b5a5b4a1b450b454b1b341 box19941_14_gram249_run0_eq (box19941_14_gram249_run32_eq)

def box19941_14_gram249 : Tree 12 := .close 41 0xb630b620b6a763a763a5a67575b4b754b054a5b3b7a3a653b25360526532b081a351b3414031632074ba43ba43b550b475a4b754a5b381b360527541b341a341403174ba43ba43b5a5b4a1b450b454b1b341
private theorem box19941_14_gram249_checked : box19941_14_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram249_run (by decide +kernel)

def box19941_14_gram247 : Tree 12 := .split 13 0x653263206052b73050b4b081708181b354b1b451b351b051b731 4 11 (86627800695451) box19941_14_gram248 box19941_14_gram249
private theorem box19941_14_gram247_checked : box19941_14_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram237_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram247_run box19941_14_gram247_left_eq box19941_14_gram247_right_eq box19941_14_gram248_checked box19941_14_gram249_checked

def box19941_14_gram237 : Tree 12 := .split 1 0xb083 1 11 (160205639698576) box19941_14_gram238 box19941_14_gram247
private theorem box19941_14_gram237_checked : box19941_14_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram237_run box19941_14_gram237_left_eq box19941_14_gram237_right_eq box19941_14_gram238_checked box19941_14_gram247_checked

def box19941_14_gram215 : Tree 12 := .split 0 0x0 3 11 (-80837648262406) box19941_14_gram216 box19941_14_gram237
private theorem box19941_14_gram215_checked : box19941_14_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram215_run box19941_14_gram215_left_eq box19941_14_gram215_right_eq box19941_14_gram216_checked box19941_14_gram237_checked

private theorem box19941_14_gram250_run : box19941_14_gram214_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram214_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram214_right

private def box19941_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_right 0 0 3 11 (-80837648262406) false).map Grid.toRows)
private def box19941_14_gram250_left : Option (Grid 12) := box19941_14_gram250_leftRows.map Grid.ofRows
private theorem box19941_14_gram250_left_eq : splitChild? row19941Orientation.signs box19941_14_gram214_right 0 0 3 11 (-80837648262406) false = box19941_14_gram250_left := by decide +kernel

private def box19941_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram214_right 0 0 3 11 (-80837648262406) true).map Grid.toRows)
private def box19941_14_gram250_right : Option (Grid 12) := box19941_14_gram250_rightRows.map Grid.ofRows
private theorem box19941_14_gram250_right_eq : splitChild? row19941Orientation.signs box19941_14_gram214_right 0 0 3 11 (-80837648262406) true = box19941_14_gram250_right := by decide +kernel

private def box19941_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram250_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731))).map Grid.toRows)
private def box19941_14_gram251_run0 : Option (Grid 12) := box19941_14_gram251_run0Rows.map Grid.ofRows
private theorem box19941_14_gram251_run0_eq : (box19941_14_gram250_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731)) = box19941_14_gram251_run0 := by decide +kernel

private theorem box19941_14_gram251_run : box19941_14_gram250_left.bind (run row19941Orientation.signs 6 0xb051b73174ba81b3b153b731) = box19941_14_gram251_run0 :=
  box19941_14_gram251_run0_eq

private def box19941_14_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram251_run0 0 0 4 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram251_left : Option (Grid 12) := box19941_14_gram251_leftRows.map Grid.ofRows
private theorem box19941_14_gram251_left_eq : splitChild? row19941Orientation.signs box19941_14_gram251_run0 0 0 4 11 (160205639698576) false = box19941_14_gram251_left := by decide +kernel

private def box19941_14_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram251_run0 0 0 4 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram251_right : Option (Grid 12) := box19941_14_gram251_rightRows.map Grid.ofRows
private theorem box19941_14_gram251_right_eq : splitChild? row19941Orientation.signs box19941_14_gram251_run0 0 0 4 11 (160205639698576) true = box19941_14_gram251_right := by decide +kernel

private def box19941_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram251_left.bind (run row19941Orientation.signs 3 0x425174ba54b1))).map Grid.toRows)
private def box19941_14_gram252_run0 : Option (Grid 12) := box19941_14_gram252_run0Rows.map Grid.ofRows
private theorem box19941_14_gram252_run0_eq : (box19941_14_gram251_left.bind (run row19941Orientation.signs 3 0x425174ba54b1)) = box19941_14_gram252_run0 := by decide +kernel

private theorem box19941_14_gram252_run : box19941_14_gram251_left.bind (run row19941Orientation.signs 3 0x425174ba54b1) = box19941_14_gram252_run0 :=
  box19941_14_gram252_run0_eq

private def box19941_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram252_run0 0 0 1 11 (148114378750152) false).map Grid.toRows)
private def box19941_14_gram252_left : Option (Grid 12) := box19941_14_gram252_leftRows.map Grid.ofRows
private theorem box19941_14_gram252_left_eq : splitChild? row19941Orientation.signs box19941_14_gram252_run0 0 0 1 11 (148114378750152) false = box19941_14_gram252_left := by decide +kernel

private def box19941_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram252_run0 0 0 1 11 (148114378750152) true).map Grid.toRows)
private def box19941_14_gram252_right : Option (Grid 12) := box19941_14_gram252_rightRows.map Grid.ofRows
private theorem box19941_14_gram252_right_eq : splitChild? row19941Orientation.signs box19941_14_gram252_run0 0 0 1 11 (148114378750152) true = box19941_14_gram252_right := by decide +kernel

private def box19941_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram252_left.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b671867184718741904174ba81b9b6a764a797b4b7a487946194b974a67491748471b741423174ba64a797b4b7a491a48794a974a1744351b74184b074bab251b051b741))).map Grid.toRows)
private def box19941_14_gram253_run0 : Option (Grid 12) := box19941_14_gram253_run0Rows.map Grid.ofRows
private theorem box19941_14_gram253_run0_eq : (box19941_14_gram252_left.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b671867184718741904174ba81b9b6a764a797b4b7a487946194b974a67491748471b741423174ba64a797b4b7a491a48794a974a1744351b74184b074bab251b051b741)) = box19941_14_gram253_run0 := by decide +kernel

private def box19941_14_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram253_run0.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b6718671))).map Grid.toRows)
private def box19941_14_gram253_run32 : Option (Grid 12) := box19941_14_gram253_run32Rows.map Grid.ofRows
private theorem box19941_14_gram253_run32_eq : (box19941_14_gram253_run0.bind (run row19941Orientation.signs 32 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b6718671)) = box19941_14_gram253_run32 := by decide +kernel

private def box19941_14_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram253_run32.bind (run row19941Orientation.signs 8 0x97219740724072302130321074ba4097))).map Grid.toRows)
private def box19941_14_gram253_run64 : Option (Grid 12) := box19941_14_gram253_run64Rows.map Grid.ofRows
private theorem box19941_14_gram253_run64_eq : (box19941_14_gram253_run32.bind (run row19941Orientation.signs 8 0x97219740724072302130321074ba4097)) = box19941_14_gram253_run64 := by decide +kernel

private theorem box19941_14_gram253_run : box19941_14_gram252_left.bind (run row19941Orientation.signs 72 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b671867184718741904174ba81b9b6a764a797b4b7a487946194b974a67491748471b741423174ba64a797b4b7a491a48794a974a1744351b74184b074bab251b051b741) = box19941_14_gram253_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b671867184718741904174ba81b9b6a764a797b4b7a487946194b974a67491748471b741423174ba64a797b4b7a491a48794a974a1744351b74184b074bab251b051b741 box19941_14_gram253_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b6718671 box19941_14_gram253_run32_eq (box19941_14_gram253_run64_eq))

def box19941_14_gram253 : Tree 12 := .close 72 0x97219740724072302130321074ba409742962196709461849174906264b1b6918691927142719761612081b961b960b9b6a764a7b7a46184b974a67491749074906264b192b1b69186919081b671867184718741904174ba81b9b6a764a797b4b7a487946194b974a67491748471b741423174ba64a797b4b7a491a48794a974a1744351b74184b074bab251b051b741
private theorem box19941_14_gram253_checked : box19941_14_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram252_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram253_run (by decide +kernel)

private def box19941_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram252_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram254_run0 : Option (Grid 12) := box19941_14_gram254_run0Rows.map Grid.ofRows
private theorem box19941_14_gram254_run0_eq : (box19941_14_gram252_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram254_run0 := by decide +kernel

private theorem box19941_14_gram254_run : box19941_14_gram252_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram254_run0 :=
  box19941_14_gram254_run0_eq

def box19941_14_gram254 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram254_checked : box19941_14_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram254_run (by decide +kernel)

def box19941_14_gram252 : Tree 12 := .split 3 0x425174ba54b1 1 11 (148114378750152) box19941_14_gram253 box19941_14_gram254
private theorem box19941_14_gram252_checked : box19941_14_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram252_run box19941_14_gram252_left_eq box19941_14_gram252_right_eq box19941_14_gram253_checked box19941_14_gram254_checked

private def box19941_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram251_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0))).map Grid.toRows)
private def box19941_14_gram255_run0 : Option (Grid 12) := box19941_14_gram255_run0Rows.map Grid.ofRows
private theorem box19941_14_gram255_run0_eq : (box19941_14_gram251_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0)) = box19941_14_gram255_run0 := by decide +kernel

private theorem box19941_14_gram255_run : box19941_14_gram251_right.bind (run row19941Orientation.signs 9 0xb7a4b783874174ba74b9b7a4b783874184b0) = box19941_14_gram255_run0 :=
  box19941_14_gram255_run0_eq

def box19941_14_gram255 : Tree 12 := .close 9 0xb7a4b783874174ba74b9b7a4b783874184b0
private theorem box19941_14_gram255_checked : box19941_14_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram255_run (by decide +kernel)

def box19941_14_gram251 : Tree 12 := .split 6 0xb051b73174ba81b3b153b731 4 11 (160205639698576) box19941_14_gram252 box19941_14_gram255
private theorem box19941_14_gram251_checked : box19941_14_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram250_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram251_run box19941_14_gram251_left_eq box19941_14_gram251_right_eq box19941_14_gram252_checked box19941_14_gram255_checked

private theorem box19941_14_gram256_run : box19941_14_gram250_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram250_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram250_right

private def box19941_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram250_right 0 0 1 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram256_left : Option (Grid 12) := box19941_14_gram256_leftRows.map Grid.ofRows
private theorem box19941_14_gram256_left_eq : splitChild? row19941Orientation.signs box19941_14_gram250_right 0 0 1 11 (160205639698576) false = box19941_14_gram256_left := by decide +kernel

private def box19941_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram250_right 0 0 1 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram256_right : Option (Grid 12) := box19941_14_gram256_rightRows.map Grid.ofRows
private theorem box19941_14_gram256_right_eq : splitChild? row19941Orientation.signs box19941_14_gram250_right 0 0 1 11 (160205639698576) true = box19941_14_gram256_right := by decide +kernel

private def box19941_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram256_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_14_gram257_run0 : Option (Grid 12) := box19941_14_gram257_run0Rows.map Grid.ofRows
private theorem box19941_14_gram257_run0_eq : (box19941_14_gram256_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_14_gram257_run0 := by decide +kernel

private theorem box19941_14_gram257_run : box19941_14_gram256_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_14_gram257_run0 :=
  box19941_14_gram257_run0_eq

private def box19941_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram257_run0 0 0 4 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram257_left : Option (Grid 12) := box19941_14_gram257_leftRows.map Grid.ofRows
private theorem box19941_14_gram257_left_eq : splitChild? row19941Orientation.signs box19941_14_gram257_run0 0 0 4 11 (160205639698576) false = box19941_14_gram257_left := by decide +kernel

private def box19941_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram257_run0 0 0 4 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram257_right : Option (Grid 12) := box19941_14_gram257_rightRows.map Grid.ofRows
private theorem box19941_14_gram257_right_eq : splitChild? row19941Orientation.signs box19941_14_gram257_run0 0 0 4 11 (160205639698576) true = box19941_14_gram257_right := by decide +kernel

private def box19941_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram257_left.bind (run row19941Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
private def box19941_14_gram258_run0 : Option (Grid 12) := box19941_14_gram258_run0Rows.map Grid.ofRows
private theorem box19941_14_gram258_run0_eq : (box19941_14_gram257_left.bind (run row19941Orientation.signs 2 0xa5b454b1)) = box19941_14_gram258_run0 := by decide +kernel

private theorem box19941_14_gram258_run : box19941_14_gram257_left.bind (run row19941Orientation.signs 2 0xa5b454b1) = box19941_14_gram258_run0 :=
  box19941_14_gram258_run0_eq

private def box19941_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram258_run0 0 0 3 11 (-50992124867593) false).map Grid.toRows)
private def box19941_14_gram258_left : Option (Grid 12) := box19941_14_gram258_leftRows.map Grid.ofRows
private theorem box19941_14_gram258_left_eq : splitChild? row19941Orientation.signs box19941_14_gram258_run0 0 0 3 11 (-50992124867593) false = box19941_14_gram258_left := by decide +kernel

private def box19941_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram258_run0 0 0 3 11 (-50992124867593) true).map Grid.toRows)
private def box19941_14_gram258_right : Option (Grid 12) := box19941_14_gram258_rightRows.map Grid.ofRows
private theorem box19941_14_gram258_right_eq : splitChild? row19941Orientation.signs box19941_14_gram258_run0 0 0 3 11 (-50992124867593) true = box19941_14_gram258_right := by decide +kernel

private def box19941_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram258_left.bind (run row19941Orientation.signs 29 0x9174a5b3978393b8a3b791a4b974a974a17487b374bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab721b253))).map Grid.toRows)
private def box19941_14_gram259_run0 : Option (Grid 12) := box19941_14_gram259_run0Rows.map Grid.ofRows
private theorem box19941_14_gram259_run0_eq : (box19941_14_gram258_left.bind (run row19941Orientation.signs 29 0x9174a5b3978393b8a3b791a4b974a974a17487b374bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab721b253)) = box19941_14_gram259_run0 := by decide +kernel

private theorem box19941_14_gram259_run : box19941_14_gram258_left.bind (run row19941Orientation.signs 29 0x9174a5b3978393b8a3b791a4b974a974a17487b374bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab721b253) = box19941_14_gram259_run0 :=
  box19941_14_gram259_run0_eq

private def box19941_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram259_run0 0 0 1 11 (137029133327610) false).map Grid.toRows)
private def box19941_14_gram259_left : Option (Grid 12) := box19941_14_gram259_leftRows.map Grid.ofRows
private theorem box19941_14_gram259_left_eq : splitChild? row19941Orientation.signs box19941_14_gram259_run0 0 0 1 11 (137029133327610) false = box19941_14_gram259_left := by decide +kernel

private def box19941_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram259_run0 0 0 1 11 (137029133327610) true).map Grid.toRows)
private def box19941_14_gram259_right : Option (Grid 12) := box19941_14_gram259_rightRows.map Grid.ofRows
private theorem box19941_14_gram259_right_eq : splitChild? row19941Orientation.signs box19941_14_gram259_run0 0 0 1 11 (137029133327610) true = box19941_14_gram259_right := by decide +kernel

private def box19941_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram259_left.bind (run row19941Orientation.signs 16 0xb632b29163b063b8b6a7b9749174b083a653b63265326391b671b051b7419731))).map Grid.toRows)
private def box19941_14_gram260_run0 : Option (Grid 12) := box19941_14_gram260_run0Rows.map Grid.ofRows
private theorem box19941_14_gram260_run0_eq : (box19941_14_gram259_left.bind (run row19941Orientation.signs 16 0xb632b29163b063b8b6a7b9749174b083a653b63265326391b671b051b7419731)) = box19941_14_gram260_run0 := by decide +kernel

private theorem box19941_14_gram260_run : box19941_14_gram259_left.bind (run row19941Orientation.signs 16 0xb632b29163b063b8b6a7b9749174b083a653b63265326391b671b051b7419731) = box19941_14_gram260_run0 :=
  box19941_14_gram260_run0_eq

def box19941_14_gram260 : Tree 12 := .close 16 0xb632b29163b063b8b6a7b9749174b083a653b63265326391b671b051b7419731
private theorem box19941_14_gram260_checked : box19941_14_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram259_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram260_run (by decide +kernel)

private def box19941_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram259_right.bind (run row19941Orientation.signs 11 0xb36263b063b8b6a7a653b63265326391b671b051b741))).map Grid.toRows)
private def box19941_14_gram261_run0 : Option (Grid 12) := box19941_14_gram261_run0Rows.map Grid.ofRows
private theorem box19941_14_gram261_run0_eq : (box19941_14_gram259_right.bind (run row19941Orientation.signs 11 0xb36263b063b8b6a7a653b63265326391b671b051b741)) = box19941_14_gram261_run0 := by decide +kernel

private theorem box19941_14_gram261_run : box19941_14_gram259_right.bind (run row19941Orientation.signs 11 0xb36263b063b8b6a7a653b63265326391b671b051b741) = box19941_14_gram261_run0 :=
  box19941_14_gram261_run0_eq

def box19941_14_gram261 : Tree 12 := .close 11 0xb36263b063b8b6a7a653b63265326391b671b051b741
private theorem box19941_14_gram261_checked : box19941_14_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram261_run (by decide +kernel)

def box19941_14_gram259 : Tree 12 := .split 29 0x9174a5b3978393b8a3b791a4b974a974a17487b374bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab721b253 1 11 (137029133327610) box19941_14_gram260 box19941_14_gram261
private theorem box19941_14_gram259_checked : box19941_14_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram259_run box19941_14_gram259_left_eq box19941_14_gram259_right_eq box19941_14_gram260_checked box19941_14_gram261_checked

private def box19941_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram258_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253))).map Grid.toRows)
private def box19941_14_gram262_run0 : Option (Grid 12) := box19941_14_gram262_run0Rows.map Grid.ofRows
private theorem box19941_14_gram262_run0_eq : (box19941_14_gram258_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253)) = box19941_14_gram262_run0 := by decide +kernel

private theorem box19941_14_gram262_run : box19941_14_gram258_right.bind (run row19941Orientation.signs 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253) = box19941_14_gram262_run0 :=
  box19941_14_gram262_run0_eq

def box19941_14_gram262 : Tree 12 := .close 14 0x861086b360b3615363b260b25362b652653232b081b3b683b083b253
private theorem box19941_14_gram262_checked : box19941_14_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram262_run (by decide +kernel)

def box19941_14_gram258 : Tree 12 := .split 2 0xa5b454b1 3 11 (-50992124867593) box19941_14_gram259 box19941_14_gram262
private theorem box19941_14_gram258_checked : box19941_14_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram258_run box19941_14_gram258_left_eq box19941_14_gram258_right_eq box19941_14_gram259_checked box19941_14_gram262_checked

private def box19941_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram257_right.bind (run row19941Orientation.signs 3 0xb9a4918484b0))).map Grid.toRows)
private def box19941_14_gram263_run0 : Option (Grid 12) := box19941_14_gram263_run0Rows.map Grid.ofRows
private theorem box19941_14_gram263_run0_eq : (box19941_14_gram257_right.bind (run row19941Orientation.signs 3 0xb9a4918484b0)) = box19941_14_gram263_run0 := by decide +kernel

private theorem box19941_14_gram263_run : box19941_14_gram257_right.bind (run row19941Orientation.signs 3 0xb9a4918484b0) = box19941_14_gram263_run0 :=
  box19941_14_gram263_run0_eq

private def box19941_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram263_run0 0 0 3 11 (-50992124867593) false).map Grid.toRows)
private def box19941_14_gram263_left : Option (Grid 12) := box19941_14_gram263_leftRows.map Grid.ofRows
private theorem box19941_14_gram263_left_eq : splitChild? row19941Orientation.signs box19941_14_gram263_run0 0 0 3 11 (-50992124867593) false = box19941_14_gram263_left := by decide +kernel

private def box19941_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram263_run0 0 0 3 11 (-50992124867593) true).map Grid.toRows)
private def box19941_14_gram263_right : Option (Grid 12) := box19941_14_gram263_rightRows.map Grid.ofRows
private theorem box19941_14_gram263_right_eq : splitChild? row19941Orientation.signs box19941_14_gram263_run0 0 0 3 11 (-50992124867593) true = box19941_14_gram263_right := by decide +kernel

private def box19941_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram263_left.bind (run row19941Orientation.signs 3 0x74bab721b253))).map Grid.toRows)
private def box19941_14_gram264_run0 : Option (Grid 12) := box19941_14_gram264_run0Rows.map Grid.ofRows
private theorem box19941_14_gram264_run0_eq : (box19941_14_gram263_left.bind (run row19941Orientation.signs 3 0x74bab721b253)) = box19941_14_gram264_run0 := by decide +kernel

private theorem box19941_14_gram264_run : box19941_14_gram263_left.bind (run row19941Orientation.signs 3 0x74bab721b253) = box19941_14_gram264_run0 :=
  box19941_14_gram264_run0_eq

private def box19941_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram264_run0 0 0 4 11 (183382146069542) false).map Grid.toRows)
private def box19941_14_gram264_left : Option (Grid 12) := box19941_14_gram264_leftRows.map Grid.ofRows
private theorem box19941_14_gram264_left_eq : splitChild? row19941Orientation.signs box19941_14_gram264_run0 0 0 4 11 (183382146069542) false = box19941_14_gram264_left := by decide +kernel

private def box19941_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram264_run0 0 0 4 11 (183382146069542) true).map Grid.toRows)
private def box19941_14_gram264_right : Option (Grid 12) := box19941_14_gram264_rightRows.map Grid.ofRows
private theorem box19941_14_gram264_right_eq : splitChild? row19941Orientation.signs box19941_14_gram264_run0 0 0 4 11 (183382146069542) true = box19941_14_gram264_right := by decide +kernel

private def box19941_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram264_left.bind (run row19941Orientation.signs 8 0x974191a797b4b74174baa9b4a1b4b741))).map Grid.toRows)
private def box19941_14_gram265_run0 : Option (Grid 12) := box19941_14_gram265_run0Rows.map Grid.ofRows
private theorem box19941_14_gram265_run0_eq : (box19941_14_gram264_left.bind (run row19941Orientation.signs 8 0x974191a797b4b74174baa9b4a1b4b741)) = box19941_14_gram265_run0 := by decide +kernel

private theorem box19941_14_gram265_run : box19941_14_gram264_left.bind (run row19941Orientation.signs 8 0x974191a797b4b74174baa9b4a1b4b741) = box19941_14_gram265_run0 :=
  box19941_14_gram265_run0_eq

def box19941_14_gram265 : Tree 12 := .close 8 0x974191a797b4b74174baa9b4a1b4b741
private theorem box19941_14_gram265_checked : box19941_14_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram265_run (by decide +kernel)

private def box19941_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram264_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_14_gram266_run0 : Option (Grid 12) := box19941_14_gram266_run0Rows.map Grid.ofRows
private theorem box19941_14_gram266_run0_eq : (box19941_14_gram264_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_14_gram266_run0 := by decide +kernel

private theorem box19941_14_gram266_run : box19941_14_gram264_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_14_gram266_run0 :=
  box19941_14_gram266_run0_eq

def box19941_14_gram266 : Tree 12 := .close 1 0xb084
private theorem box19941_14_gram266_checked : box19941_14_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram266_run (by decide +kernel)

def box19941_14_gram264 : Tree 12 := .split 3 0x74bab721b253 4 11 (183382146069542) box19941_14_gram265 box19941_14_gram266
private theorem box19941_14_gram264_checked : box19941_14_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram263_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram264_run box19941_14_gram264_left_eq box19941_14_gram264_right_eq box19941_14_gram265_checked box19941_14_gram266_checked

private def box19941_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram263_right.bind (run row19941Orientation.signs 9 0x906363b2b652653232b093b8b683b083b253))).map Grid.toRows)
private def box19941_14_gram267_run0 : Option (Grid 12) := box19941_14_gram267_run0Rows.map Grid.ofRows
private theorem box19941_14_gram267_run0_eq : (box19941_14_gram263_right.bind (run row19941Orientation.signs 9 0x906363b2b652653232b093b8b683b083b253)) = box19941_14_gram267_run0 := by decide +kernel

private theorem box19941_14_gram267_run : box19941_14_gram263_right.bind (run row19941Orientation.signs 9 0x906363b2b652653232b093b8b683b083b253) = box19941_14_gram267_run0 :=
  box19941_14_gram267_run0_eq

def box19941_14_gram267 : Tree 12 := .close 9 0x906363b2b652653232b093b8b683b083b253
private theorem box19941_14_gram267_checked : box19941_14_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram267_run (by decide +kernel)

def box19941_14_gram263 : Tree 12 := .split 3 0xb9a4918484b0 3 11 (-50992124867593) box19941_14_gram264 box19941_14_gram267
private theorem box19941_14_gram263_checked : box19941_14_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram257_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram263_run box19941_14_gram263_left_eq box19941_14_gram263_right_eq box19941_14_gram264_checked box19941_14_gram267_checked

def box19941_14_gram257 : Tree 12 := .split 1 0xb051 4 11 (160205639698576) box19941_14_gram258 box19941_14_gram263
private theorem box19941_14_gram257_checked : box19941_14_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram257_run box19941_14_gram257_left_eq box19941_14_gram257_right_eq box19941_14_gram258_checked box19941_14_gram263_checked

private def box19941_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram256_right.bind (run row19941Orientation.signs 8 0x74bab730b081708181b3b351b051b731))).map Grid.toRows)
private def box19941_14_gram268_run0 : Option (Grid 12) := box19941_14_gram268_run0Rows.map Grid.ofRows
private theorem box19941_14_gram268_run0_eq : (box19941_14_gram256_right.bind (run row19941Orientation.signs 8 0x74bab730b081708181b3b351b051b731)) = box19941_14_gram268_run0 := by decide +kernel

private theorem box19941_14_gram268_run : box19941_14_gram256_right.bind (run row19941Orientation.signs 8 0x74bab730b081708181b3b351b051b731) = box19941_14_gram268_run0 :=
  box19941_14_gram268_run0_eq

private def box19941_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram268_run0 0 0 4 11 (160205639698576) false).map Grid.toRows)
private def box19941_14_gram268_left : Option (Grid 12) := box19941_14_gram268_leftRows.map Grid.ofRows
private theorem box19941_14_gram268_left_eq : splitChild? row19941Orientation.signs box19941_14_gram268_run0 0 0 4 11 (160205639698576) false = box19941_14_gram268_left := by decide +kernel

private def box19941_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram268_run0 0 0 4 11 (160205639698576) true).map Grid.toRows)
private def box19941_14_gram268_right : Option (Grid 12) := box19941_14_gram268_rightRows.map Grid.ofRows
private theorem box19941_14_gram268_right_eq : splitChild? row19941Orientation.signs box19941_14_gram268_run0 0 0 4 11 (160205639698576) true = box19941_14_gram268_right := by decide +kernel

private def box19941_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram268_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1))).map Grid.toRows)
private def box19941_14_gram269_run0 : Option (Grid 12) := box19941_14_gram269_run0Rows.map Grid.ofRows
private theorem box19941_14_gram269_run0_eq : (box19941_14_gram268_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1)) = box19941_14_gram269_run0 := by decide +kernel

private theorem box19941_14_gram269_run : box19941_14_gram268_left.bind (run row19941Orientation.signs 4 0xb253b341435154b1) = box19941_14_gram269_run0 :=
  box19941_14_gram269_run0_eq

private def box19941_14_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram269_run0 0 0 1 11 (183382146069542) false).map Grid.toRows)
private def box19941_14_gram269_left : Option (Grid 12) := box19941_14_gram269_leftRows.map Grid.ofRows
private theorem box19941_14_gram269_left_eq : splitChild? row19941Orientation.signs box19941_14_gram269_run0 0 0 1 11 (183382146069542) false = box19941_14_gram269_left := by decide +kernel

private def box19941_14_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram269_run0 0 0 1 11 (183382146069542) true).map Grid.toRows)
private def box19941_14_gram269_right : Option (Grid 12) := box19941_14_gram269_rightRows.map Grid.ofRows
private theorem box19941_14_gram269_right_eq : splitChild? row19941Orientation.signs box19941_14_gram269_run0 0 0 1 11 (183382146069542) true = box19941_14_gram269_right := by decide +kernel

private def box19941_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram269_left.bind (run row19941Orientation.signs 12 0xb031b386b6326381b67181b0b7306120605280b150b1b051))).map Grid.toRows)
private def box19941_14_gram270_run0 : Option (Grid 12) := box19941_14_gram270_run0Rows.map Grid.ofRows
private theorem box19941_14_gram270_run0_eq : (box19941_14_gram269_left.bind (run row19941Orientation.signs 12 0xb031b386b6326381b67181b0b7306120605280b150b1b051)) = box19941_14_gram270_run0 := by decide +kernel

private theorem box19941_14_gram270_run : box19941_14_gram269_left.bind (run row19941Orientation.signs 12 0xb031b386b6326381b67181b0b7306120605280b150b1b051) = box19941_14_gram270_run0 :=
  box19941_14_gram270_run0_eq

def box19941_14_gram270 : Tree 12 := .close 12 0xb031b386b6326381b67181b0b7306120605280b150b1b051
private theorem box19941_14_gram270_checked : box19941_14_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram269_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram270_run (by decide +kernel)

private def box19941_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram269_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram271_run0 : Option (Grid 12) := box19941_14_gram271_run0Rows.map Grid.ofRows
private theorem box19941_14_gram271_run0_eq : (box19941_14_gram269_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram271_run0 := by decide +kernel

private theorem box19941_14_gram271_run : box19941_14_gram269_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram271_run0 :=
  box19941_14_gram271_run0_eq

def box19941_14_gram271 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram271_checked : box19941_14_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram269_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram271_run (by decide +kernel)

def box19941_14_gram269 : Tree 12 := .split 4 0xb253b341435154b1 1 11 (183382146069542) box19941_14_gram270 box19941_14_gram271
private theorem box19941_14_gram269_checked : box19941_14_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram269_run box19941_14_gram269_left_eq box19941_14_gram269_right_eq box19941_14_gram270_checked box19941_14_gram271_checked

private def box19941_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram268_right.bind (run row19941Orientation.signs 21 0x8194917497837481874184b074ba93b8b7a4b97474814081874184b0b73074bab7a470814081874184b0))).map Grid.toRows)
private def box19941_14_gram272_run0 : Option (Grid 12) := box19941_14_gram272_run0Rows.map Grid.ofRows
private theorem box19941_14_gram272_run0_eq : (box19941_14_gram268_right.bind (run row19941Orientation.signs 21 0x8194917497837481874184b074ba93b8b7a4b97474814081874184b0b73074bab7a470814081874184b0)) = box19941_14_gram272_run0 := by decide +kernel

private theorem box19941_14_gram272_run : box19941_14_gram268_right.bind (run row19941Orientation.signs 21 0x8194917497837481874184b074ba93b8b7a4b97474814081874184b0b73074bab7a470814081874184b0) = box19941_14_gram272_run0 :=
  box19941_14_gram272_run0_eq

def box19941_14_gram272 : Tree 12 := .close 21 0x8194917497837481874184b074ba93b8b7a4b97474814081874184b0b73074bab7a470814081874184b0
private theorem box19941_14_gram272_checked : box19941_14_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram272_run (by decide +kernel)

def box19941_14_gram268 : Tree 12 := .split 8 0x74bab730b081708181b3b351b051b731 4 11 (160205639698576) box19941_14_gram269 box19941_14_gram272
private theorem box19941_14_gram268_checked : box19941_14_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram268_run box19941_14_gram268_left_eq box19941_14_gram268_right_eq box19941_14_gram269_checked box19941_14_gram272_checked

def box19941_14_gram256 : Tree 12 := .split 0 0x0 1 11 (160205639698576) box19941_14_gram257 box19941_14_gram268
private theorem box19941_14_gram256_checked : box19941_14_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram250_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram256_run box19941_14_gram256_left_eq box19941_14_gram256_right_eq box19941_14_gram257_checked box19941_14_gram268_checked

def box19941_14_gram250 : Tree 12 := .split 0 0x0 3 11 (-80837648262406) box19941_14_gram251 box19941_14_gram256
private theorem box19941_14_gram250_checked : box19941_14_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram250_run box19941_14_gram250_left_eq box19941_14_gram250_right_eq box19941_14_gram251_checked box19941_14_gram256_checked

def box19941_14_gram214 : Tree 12 := .split 10 0x75326571632061207253615360526032b3515021 4 11 (113852626956644) box19941_14_gram215 box19941_14_gram250
theorem box19941_14_gram214_checked : box19941_14_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram214_run box19941_14_gram214_left_eq box19941_14_gram214_right_eq box19941_14_gram215_checked box19941_14_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
