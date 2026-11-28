module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram208_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_8_gram209_run0 : Option (Grid 12) := box12112_8_gram209_run0Rows.map Grid.ofRows
private theorem box12112_8_gram209_run0_eq : (box12112_8_gram208_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_8_gram209_run0 := by decide +kernel

private theorem box12112_8_gram209_run : box12112_8_gram208_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_8_gram209_run0 :=
  box12112_8_gram209_run0_eq

private def box12112_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram209_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram209_left : Option (Grid 12) := box12112_8_gram209_leftRows.map Grid.ofRows
private theorem box12112_8_gram209_left_eq : splitChild? row12112Orientation.signs box12112_8_gram209_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram209_left := by decide +kernel

private def box12112_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram209_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram209_right : Option (Grid 12) := box12112_8_gram209_rightRows.map Grid.ofRows
private theorem box12112_8_gram209_right_eq : splitChild? row12112Orientation.signs box12112_8_gram209_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram209_right := by decide +kernel

private theorem box12112_8_gram210_run : box12112_8_gram209_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram209_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram209_left

private def box12112_8_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram209_left 0 0 2 3 (50884853689072) false).map Grid.toRows)
private def box12112_8_gram210_left : Option (Grid 12) := box12112_8_gram210_leftRows.map Grid.ofRows
private theorem box12112_8_gram210_left_eq : splitChild? row12112Orientation.signs box12112_8_gram209_left 0 0 2 3 (50884853689072) false = box12112_8_gram210_left := by decide +kernel

private def box12112_8_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram209_left 0 0 2 3 (50884853689072) true).map Grid.toRows)
private def box12112_8_gram210_right : Option (Grid 12) := box12112_8_gram210_rightRows.map Grid.ofRows
private theorem box12112_8_gram210_right_eq : splitChild? row12112Orientation.signs box12112_8_gram209_left 0 0 2 3 (50884853689072) true = box12112_8_gram210_right := by decide +kernel

private def box12112_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram210_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_8_gram211_run0 : Option (Grid 12) := box12112_8_gram211_run0Rows.map Grid.ofRows
private theorem box12112_8_gram211_run0_eq : (box12112_8_gram210_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_8_gram211_run0 := by decide +kernel

private theorem box12112_8_gram211_run : box12112_8_gram210_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_8_gram211_run0 :=
  box12112_8_gram211_run0_eq

private def box12112_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram211_run0 0 0 3 6 (-59632418892745) false).map Grid.toRows)
private def box12112_8_gram211_left : Option (Grid 12) := box12112_8_gram211_leftRows.map Grid.ofRows
private theorem box12112_8_gram211_left_eq : splitChild? row12112Orientation.signs box12112_8_gram211_run0 0 0 3 6 (-59632418892745) false = box12112_8_gram211_left := by decide +kernel

private def box12112_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram211_run0 0 0 3 6 (-59632418892745) true).map Grid.toRows)
private def box12112_8_gram211_right : Option (Grid 12) := box12112_8_gram211_rightRows.map Grid.ofRows
private theorem box12112_8_gram211_right_eq : splitChild? row12112Orientation.signs box12112_8_gram211_run0 0 0 3 6 (-59632418892745) true = box12112_8_gram211_right := by decide +kernel

private def box12112_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram211_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_8_gram212_run0 : Option (Grid 12) := box12112_8_gram212_run0Rows.map Grid.ofRows
private theorem box12112_8_gram212_run0_eq : (box12112_8_gram211_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_8_gram212_run0 := by decide +kernel

private theorem box12112_8_gram212_run : box12112_8_gram211_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_8_gram212_run0 :=
  box12112_8_gram212_run0_eq

private def box12112_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram212_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram212_left : Option (Grid 12) := box12112_8_gram212_leftRows.map Grid.ofRows
private theorem box12112_8_gram212_left_eq : splitChild? row12112Orientation.signs box12112_8_gram212_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram212_left := by decide +kernel

private def box12112_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram212_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram212_right : Option (Grid 12) := box12112_8_gram212_rightRows.map Grid.ofRows
private theorem box12112_8_gram212_right_eq : splitChild? row12112Orientation.signs box12112_8_gram212_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram212_right := by decide +kernel

private theorem box12112_8_gram213_run : box12112_8_gram212_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram212_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram212_left

private def box12112_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram212_left 0 0 2 3 (34394896808491) false).map Grid.toRows)
private def box12112_8_gram213_left : Option (Grid 12) := box12112_8_gram213_leftRows.map Grid.ofRows
private theorem box12112_8_gram213_left_eq : splitChild? row12112Orientation.signs box12112_8_gram212_left 0 0 2 3 (34394896808491) false = box12112_8_gram213_left := by decide +kernel

private def box12112_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram212_left 0 0 2 3 (34394896808491) true).map Grid.toRows)
private def box12112_8_gram213_right : Option (Grid 12) := box12112_8_gram213_rightRows.map Grid.ofRows
private theorem box12112_8_gram213_right_eq : splitChild? row12112Orientation.signs box12112_8_gram212_left 0 0 2 3 (34394896808491) true = box12112_8_gram213_right := by decide +kernel

private def box12112_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram213_left.bind (run row12112Orientation.signs 27 0x428342634382843242814361843142314310429661946483843140314310403191839362438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_8_gram214_run0 : Option (Grid 12) := box12112_8_gram214_run0Rows.map Grid.ofRows
private theorem box12112_8_gram214_run0_eq : (box12112_8_gram213_left.bind (run row12112Orientation.signs 27 0x428342634382843242814361843142314310429661946483843140314310403191839362438192839362813292868163863261322130)) = box12112_8_gram214_run0 := by decide +kernel

private theorem box12112_8_gram214_run : box12112_8_gram213_left.bind (run row12112Orientation.signs 27 0x428342634382843242814361843142314310429661946483843140314310403191839362438192839362813292868163863261322130) = box12112_8_gram214_run0 :=
  box12112_8_gram214_run0_eq

def box12112_8_gram214 : Tree 12 := .close 27 0x428342634382843242814361843142314310429661946483843140314310403191839362438192839362813292868163863261322130
private theorem box12112_8_gram214_checked : box12112_8_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram214_run (by decide +kernel)

private def box12112_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram213_right.bind (run row12112Orientation.signs 12 0x316061946480403143819182863281326132803260322130))).map Grid.toRows)
private def box12112_8_gram215_run0 : Option (Grid 12) := box12112_8_gram215_run0Rows.map Grid.ofRows
private theorem box12112_8_gram215_run0_eq : (box12112_8_gram213_right.bind (run row12112Orientation.signs 12 0x316061946480403143819182863281326132803260322130)) = box12112_8_gram215_run0 := by decide +kernel

private theorem box12112_8_gram215_run : box12112_8_gram213_right.bind (run row12112Orientation.signs 12 0x316061946480403143819182863281326132803260322130) = box12112_8_gram215_run0 :=
  box12112_8_gram215_run0_eq

def box12112_8_gram215 : Tree 12 := .close 12 0x316061946480403143819182863281326132803260322130
private theorem box12112_8_gram215_checked : box12112_8_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram215_run (by decide +kernel)

def box12112_8_gram213 : Tree 12 := .split 0 0x0 2 3 (34394896808491) box12112_8_gram214 box12112_8_gram215
private theorem box12112_8_gram213_checked : box12112_8_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram213_run box12112_8_gram213_left_eq box12112_8_gram213_right_eq box12112_8_gram214_checked box12112_8_gram215_checked

private def box12112_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram212_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_8_gram216_run0 : Option (Grid 12) := box12112_8_gram216_run0Rows.map Grid.ofRows
private theorem box12112_8_gram216_run0_eq : (box12112_8_gram212_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_8_gram216_run0 := by decide +kernel

private theorem box12112_8_gram216_run : box12112_8_gram212_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_8_gram216_run0 :=
  box12112_8_gram216_run0_eq

private def box12112_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram216_run0 0 0 2 3 (34394896808491) false).map Grid.toRows)
private def box12112_8_gram216_left : Option (Grid 12) := box12112_8_gram216_leftRows.map Grid.ofRows
private theorem box12112_8_gram216_left_eq : splitChild? row12112Orientation.signs box12112_8_gram216_run0 0 0 2 3 (34394896808491) false = box12112_8_gram216_left := by decide +kernel

private def box12112_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram216_run0 0 0 2 3 (34394896808491) true).map Grid.toRows)
private def box12112_8_gram216_right : Option (Grid 12) := box12112_8_gram216_rightRows.map Grid.ofRows
private theorem box12112_8_gram216_right_eq : splitChild? row12112Orientation.signs box12112_8_gram216_run0 0 0 2 3 (34394896808491) true = box12112_8_gram216_right := by decide +kernel

private def box12112_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram216_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632))).map Grid.toRows)
private def box12112_8_gram217_run0 : Option (Grid 12) := box12112_8_gram217_run0Rows.map Grid.ofRows
private theorem box12112_8_gram217_run0_eq : (box12112_8_gram216_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632)) = box12112_8_gram217_run0 := by decide +kernel

private theorem box12112_8_gram217_run : box12112_8_gram216_left.bind (run row12112Orientation.signs 11 0x32b772b6b2767683b273863263b7b376768372838632) = box12112_8_gram217_run0 :=
  box12112_8_gram217_run0_eq

def box12112_8_gram217 : Tree 12 := .close 11 0x32b772b6b2767683b273863263b7b376768372838632
private theorem box12112_8_gram217_checked : box12112_8_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram217_run (by decide +kernel)

private def box12112_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram216_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130))).map Grid.toRows)
private def box12112_8_gram218_run0 : Option (Grid 12) := box12112_8_gram218_run0Rows.map Grid.ofRows
private theorem box12112_8_gram218_run0_eq : (box12112_8_gram216_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130)) = box12112_8_gram218_run0 := by decide +kernel

private theorem box12112_8_gram218_run : box12112_8_gram216_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130) = box12112_8_gram218_run0 :=
  box12112_8_gram218_run0_eq

def box12112_8_gram218 : Tree 12 := .close 10 0x8431432184604310421040314381813260322130
private theorem box12112_8_gram218_checked : box12112_8_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram218_run (by decide +kernel)

def box12112_8_gram216 : Tree 12 := .split 2 0x42858632 2 3 (34394896808491) box12112_8_gram217 box12112_8_gram218
private theorem box12112_8_gram216_checked : box12112_8_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram216_run box12112_8_gram216_left_eq box12112_8_gram216_right_eq box12112_8_gram217_checked box12112_8_gram218_checked

def box12112_8_gram212 : Tree 12 := .split 2 0x61306032 2 8 (-88234466724836) box12112_8_gram213 box12112_8_gram216
private theorem box12112_8_gram212_checked : box12112_8_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram212_run box12112_8_gram212_left_eq box12112_8_gram212_right_eq box12112_8_gram213_checked box12112_8_gram216_checked

private def box12112_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram211_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_8_gram219_run0 : Option (Grid 12) := box12112_8_gram219_run0Rows.map Grid.ofRows
private theorem box12112_8_gram219_run0_eq : (box12112_8_gram211_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_8_gram219_run0 := by decide +kernel

private theorem box12112_8_gram219_run : box12112_8_gram211_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_8_gram219_run0 :=
  box12112_8_gram219_run0_eq

private def box12112_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram219_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram219_left : Option (Grid 12) := box12112_8_gram219_leftRows.map Grid.ofRows
private theorem box12112_8_gram219_left_eq : splitChild? row12112Orientation.signs box12112_8_gram219_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram219_left := by decide +kernel

private def box12112_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram219_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram219_right : Option (Grid 12) := box12112_8_gram219_rightRows.map Grid.ofRows
private theorem box12112_8_gram219_right_eq : splitChild? row12112Orientation.signs box12112_8_gram219_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram219_right := by decide +kernel

private theorem box12112_8_gram220_run : box12112_8_gram219_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram219_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram219_left

private def box12112_8_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram219_left 0 0 2 3 (34394896808491) false).map Grid.toRows)
private def box12112_8_gram220_left : Option (Grid 12) := box12112_8_gram220_leftRows.map Grid.ofRows
private theorem box12112_8_gram220_left_eq : splitChild? row12112Orientation.signs box12112_8_gram219_left 0 0 2 3 (34394896808491) false = box12112_8_gram220_left := by decide +kernel

private def box12112_8_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram219_left 0 0 2 3 (34394896808491) true).map Grid.toRows)
private def box12112_8_gram220_right : Option (Grid 12) := box12112_8_gram220_rightRows.map Grid.ofRows
private theorem box12112_8_gram220_right_eq : splitChild? row12112Orientation.signs box12112_8_gram219_left 0 0 2 3 (34394896808491) true = box12112_8_gram220_right := by decide +kernel

private def box12112_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram220_left.bind (run row12112Orientation.signs 14 0xb36263b7b3877683b873b273b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_8_gram221_run0 : Option (Grid 12) := box12112_8_gram221_run0Rows.map Grid.ofRows
private theorem box12112_8_gram221_run0_eq : (box12112_8_gram220_left.bind (run row12112Orientation.signs 14 0xb36263b7b3877683b873b273b863b372863263b7b276768372838632)) = box12112_8_gram221_run0 := by decide +kernel

private theorem box12112_8_gram221_run : box12112_8_gram220_left.bind (run row12112Orientation.signs 14 0xb36263b7b3877683b873b273b863b372863263b7b276768372838632) = box12112_8_gram221_run0 :=
  box12112_8_gram221_run0_eq

def box12112_8_gram221 : Tree 12 := .close 14 0xb36263b7b3877683b873b273b863b372863263b7b276768372838632
private theorem box12112_8_gram221_checked : box12112_8_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram220_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram221_run (by decide +kernel)

private def box12112_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram220_right.bind (run row12112Orientation.signs 10 0x6321619464804031438191828132613260322130))).map Grid.toRows)
private def box12112_8_gram222_run0 : Option (Grid 12) := box12112_8_gram222_run0Rows.map Grid.ofRows
private theorem box12112_8_gram222_run0_eq : (box12112_8_gram220_right.bind (run row12112Orientation.signs 10 0x6321619464804031438191828132613260322130)) = box12112_8_gram222_run0 := by decide +kernel

private theorem box12112_8_gram222_run : box12112_8_gram220_right.bind (run row12112Orientation.signs 10 0x6321619464804031438191828132613260322130) = box12112_8_gram222_run0 :=
  box12112_8_gram222_run0_eq

def box12112_8_gram222 : Tree 12 := .close 10 0x6321619464804031438191828132613260322130
private theorem box12112_8_gram222_checked : box12112_8_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram220_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram222_run (by decide +kernel)

def box12112_8_gram220 : Tree 12 := .split 0 0x0 2 3 (34394896808491) box12112_8_gram221 box12112_8_gram222
private theorem box12112_8_gram220_checked : box12112_8_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram220_run box12112_8_gram220_left_eq box12112_8_gram220_right_eq box12112_8_gram221_checked box12112_8_gram222_checked

private def box12112_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram219_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_8_gram223_run0 : Option (Grid 12) := box12112_8_gram223_run0Rows.map Grid.ofRows
private theorem box12112_8_gram223_run0_eq : (box12112_8_gram219_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_8_gram223_run0 := by decide +kernel

private theorem box12112_8_gram223_run : box12112_8_gram219_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_8_gram223_run0 :=
  box12112_8_gram223_run0_eq

def box12112_8_gram223 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_8_gram223_checked : box12112_8_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram223_run (by decide +kernel)

def box12112_8_gram219 : Tree 12 := .split 4 0x8632865265326130 2 8 (-88234466724836) box12112_8_gram220 box12112_8_gram223
private theorem box12112_8_gram219_checked : box12112_8_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram219_run box12112_8_gram219_left_eq box12112_8_gram219_right_eq box12112_8_gram220_checked box12112_8_gram223_checked

def box12112_8_gram211 : Tree 12 := .split 3 0x865265326032 3 6 (-59632418892745) box12112_8_gram212 box12112_8_gram219
private theorem box12112_8_gram211_checked : box12112_8_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram211_run box12112_8_gram211_left_eq box12112_8_gram211_right_eq box12112_8_gram212_checked box12112_8_gram219_checked

private theorem box12112_8_gram224_run : box12112_8_gram210_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram210_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram210_right

private def box12112_8_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram210_right 0 0 3 6 (-59632418892745) false).map Grid.toRows)
private def box12112_8_gram224_left : Option (Grid 12) := box12112_8_gram224_leftRows.map Grid.ofRows
private theorem box12112_8_gram224_left_eq : splitChild? row12112Orientation.signs box12112_8_gram210_right 0 0 3 6 (-59632418892745) false = box12112_8_gram224_left := by decide +kernel

private def box12112_8_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram210_right 0 0 3 6 (-59632418892745) true).map Grid.toRows)
private def box12112_8_gram224_right : Option (Grid 12) := box12112_8_gram224_rightRows.map Grid.ofRows
private theorem box12112_8_gram224_right_eq : splitChild? row12112Orientation.signs box12112_8_gram210_right 0 0 3 6 (-59632418892745) true = box12112_8_gram224_right := by decide +kernel

private def box12112_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram224_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_8_gram225_run0 : Option (Grid 12) := box12112_8_gram225_run0Rows.map Grid.ofRows
private theorem box12112_8_gram225_run0_eq : (box12112_8_gram224_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_8_gram225_run0 := by decide +kernel

private theorem box12112_8_gram225_run : box12112_8_gram224_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_8_gram225_run0 :=
  box12112_8_gram225_run0_eq

private def box12112_8_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram225_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram225_left : Option (Grid 12) := box12112_8_gram225_leftRows.map Grid.ofRows
private theorem box12112_8_gram225_left_eq : splitChild? row12112Orientation.signs box12112_8_gram225_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram225_left := by decide +kernel

private def box12112_8_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram225_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram225_right : Option (Grid 12) := box12112_8_gram225_rightRows.map Grid.ofRows
private theorem box12112_8_gram225_right_eq : splitChild? row12112Orientation.signs box12112_8_gram225_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram225_right := by decide +kernel

private def box12112_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram225_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_8_gram226_run0 : Option (Grid 12) := box12112_8_gram226_run0Rows.map Grid.ofRows
private theorem box12112_8_gram226_run0_eq : (box12112_8_gram225_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_8_gram226_run0 := by decide +kernel

private theorem box12112_8_gram226_run : box12112_8_gram225_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_8_gram226_run0 :=
  box12112_8_gram226_run0_eq

private def box12112_8_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram226_run0 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram226_left : Option (Grid 12) := box12112_8_gram226_leftRows.map Grid.ofRows
private theorem box12112_8_gram226_left_eq : splitChild? row12112Orientation.signs box12112_8_gram226_run0 0 0 2 3 (67374810569653) false = box12112_8_gram226_left := by decide +kernel

private def box12112_8_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram226_run0 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram226_right : Option (Grid 12) := box12112_8_gram226_rightRows.map Grid.ofRows
private theorem box12112_8_gram226_right_eq : splitChild? row12112Orientation.signs box12112_8_gram226_run0 0 0 2 3 (67374810569653) true = box12112_8_gram226_right := by decide +kernel

private def box12112_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram226_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130))).map Grid.toRows)
private def box12112_8_gram227_run0 : Option (Grid 12) := box12112_8_gram227_run0Rows.map Grid.ofRows
private theorem box12112_8_gram227_run0_eq : (box12112_8_gram226_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130)) = box12112_8_gram227_run0 := by decide +kernel

private theorem box12112_8_gram227_run : box12112_8_gram226_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130) = box12112_8_gram227_run0 :=
  box12112_8_gram227_run0_eq

def box12112_8_gram227 : Tree 12 := .close 13 0x8296865265989285956395629362653292717283538286322130
private theorem box12112_8_gram227_checked : box12112_8_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram227_run (by decide +kernel)

private def box12112_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram226_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130))).map Grid.toRows)
private def box12112_8_gram228_run0 : Option (Grid 12) := box12112_8_gram228_run0Rows.map Grid.ofRows
private theorem box12112_8_gram228_run0_eq : (box12112_8_gram226_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130)) = box12112_8_gram228_run0 := by decide +kernel

private theorem box12112_8_gram228_run : box12112_8_gram226_right.bind (run row12112Orientation.signs 8 0x82969286928595628632653292712130) = box12112_8_gram228_run0 :=
  box12112_8_gram228_run0_eq

def box12112_8_gram228 : Tree 12 := .close 8 0x82969286928595628632653292712130
private theorem box12112_8_gram228_checked : box12112_8_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram228_run (by decide +kernel)

def box12112_8_gram226 : Tree 12 := .split 1 0x7283 2 3 (67374810569653) box12112_8_gram227 box12112_8_gram228
private theorem box12112_8_gram226_checked : box12112_8_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram226_run box12112_8_gram226_left_eq box12112_8_gram226_right_eq box12112_8_gram227_checked box12112_8_gram228_checked

private def box12112_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram225_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_8_gram229_run0 : Option (Grid 12) := box12112_8_gram229_run0Rows.map Grid.ofRows
private theorem box12112_8_gram229_run0_eq : (box12112_8_gram225_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_8_gram229_run0 := by decide +kernel

private theorem box12112_8_gram229_run : box12112_8_gram225_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_8_gram229_run0 :=
  box12112_8_gram229_run0_eq

private def box12112_8_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram229_run0 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram229_left : Option (Grid 12) := box12112_8_gram229_leftRows.map Grid.ofRows
private theorem box12112_8_gram229_left_eq : splitChild? row12112Orientation.signs box12112_8_gram229_run0 0 0 2 3 (67374810569653) false = box12112_8_gram229_left := by decide +kernel

private def box12112_8_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram229_run0 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram229_right : Option (Grid 12) := box12112_8_gram229_rightRows.map Grid.ofRows
private theorem box12112_8_gram229_right_eq : splitChild? row12112Orientation.signs box12112_8_gram229_run0 0 0 2 3 (67374810569653) true = box12112_8_gram229_right := by decide +kernel

private def box12112_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram229_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_8_gram230_run0 : Option (Grid 12) := box12112_8_gram230_run0Rows.map Grid.ofRows
private theorem box12112_8_gram230_run0_eq : (box12112_8_gram229_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130)) = box12112_8_gram230_run0 := by decide +kernel

private theorem box12112_8_gram230_run : box12112_8_gram229_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130) = box12112_8_gram230_run0 :=
  box12112_8_gram230_run0_eq

def box12112_8_gram230 : Tree 12 := .close 14 0x86428432428184314321431042104031863243818652653281322130
private theorem box12112_8_gram230_checked : box12112_8_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram230_run (by decide +kernel)

private def box12112_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram229_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130))).map Grid.toRows)
private def box12112_8_gram231_run0 : Option (Grid 12) := box12112_8_gram231_run0Rows.map Grid.ofRows
private theorem box12112_8_gram231_run0_eq : (box12112_8_gram229_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130)) = box12112_8_gram231_run0 := by decide +kernel

private theorem box12112_8_gram231_run : box12112_8_gram229_right.bind (run row12112Orientation.signs 9 0x956286526532927172837183538281322130) = box12112_8_gram231_run0 :=
  box12112_8_gram231_run0_eq

private def box12112_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram231_run0 0 0 3 6 (-71681635420584) false).map Grid.toRows)
private def box12112_8_gram231_left : Option (Grid 12) := box12112_8_gram231_leftRows.map Grid.ofRows
private theorem box12112_8_gram231_left_eq : splitChild? row12112Orientation.signs box12112_8_gram231_run0 0 0 3 6 (-71681635420584) false = box12112_8_gram231_left := by decide +kernel

private def box12112_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram231_run0 0 0 3 6 (-71681635420584) true).map Grid.toRows)
private def box12112_8_gram231_right : Option (Grid 12) := box12112_8_gram231_rightRows.map Grid.ofRows
private theorem box12112_8_gram231_right_eq : splitChild? row12112Orientation.signs box12112_8_gram231_run0 0 0 3 6 (-71681635420584) true = box12112_8_gram231_right := by decide +kernel

private def box12112_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram231_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_8_gram232_run0 : Option (Grid 12) := box12112_8_gram232_run0Rows.map Grid.ofRows
private theorem box12112_8_gram232_run0_eq : (box12112_8_gram231_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_8_gram232_run0 := by decide +kernel

private theorem box12112_8_gram232_run : box12112_8_gram231_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_8_gram232_run0 :=
  box12112_8_gram232_run0_eq

def box12112_8_gram232 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_8_gram232_checked : box12112_8_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram232_run (by decide +kernel)

private def box12112_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram231_right.bind (run row12112Orientation.signs 13 0x8296928595639582658253829362863282969286926393628632))).map Grid.toRows)
private def box12112_8_gram233_run0 : Option (Grid 12) := box12112_8_gram233_run0Rows.map Grid.ofRows
private theorem box12112_8_gram233_run0_eq : (box12112_8_gram231_right.bind (run row12112Orientation.signs 13 0x8296928595639582658253829362863282969286926393628632)) = box12112_8_gram233_run0 := by decide +kernel

private theorem box12112_8_gram233_run : box12112_8_gram231_right.bind (run row12112Orientation.signs 13 0x8296928595639582658253829362863282969286926393628632) = box12112_8_gram233_run0 :=
  box12112_8_gram233_run0_eq

def box12112_8_gram233 : Tree 12 := .close 13 0x8296928595639582658253829362863282969286926393628632
private theorem box12112_8_gram233_checked : box12112_8_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram233_run (by decide +kernel)

def box12112_8_gram231 : Tree 12 := .split 9 0x956286526532927172837183538281322130 3 6 (-71681635420584) box12112_8_gram232 box12112_8_gram233
private theorem box12112_8_gram231_checked : box12112_8_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram231_run box12112_8_gram231_left_eq box12112_8_gram231_right_eq box12112_8_gram232_checked box12112_8_gram233_checked

def box12112_8_gram229 : Tree 12 := .split 1 0x4285 2 3 (67374810569653) box12112_8_gram230 box12112_8_gram231
private theorem box12112_8_gram229_checked : box12112_8_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram229_run box12112_8_gram229_left_eq box12112_8_gram229_right_eq box12112_8_gram230_checked box12112_8_gram231_checked

def box12112_8_gram225 : Tree 12 := .split 1 0x8673 2 8 (-88234466724836) box12112_8_gram226 box12112_8_gram229
private theorem box12112_8_gram225_checked : box12112_8_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram225_run box12112_8_gram225_left_eq box12112_8_gram225_right_eq box12112_8_gram226_checked box12112_8_gram229_checked

private def box12112_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram224_right.bind (run row12112Orientation.signs 5 0x61305120506365326032))).map Grid.toRows)
private def box12112_8_gram234_run0 : Option (Grid 12) := box12112_8_gram234_run0Rows.map Grid.ofRows
private theorem box12112_8_gram234_run0_eq : (box12112_8_gram224_right.bind (run row12112Orientation.signs 5 0x61305120506365326032)) = box12112_8_gram234_run0 := by decide +kernel

private theorem box12112_8_gram234_run : box12112_8_gram224_right.bind (run row12112Orientation.signs 5 0x61305120506365326032) = box12112_8_gram234_run0 :=
  box12112_8_gram234_run0_eq

private def box12112_8_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram234_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram234_left : Option (Grid 12) := box12112_8_gram234_leftRows.map Grid.ofRows
private theorem box12112_8_gram234_left_eq : splitChild? row12112Orientation.signs box12112_8_gram234_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram234_left := by decide +kernel

private def box12112_8_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram234_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram234_right : Option (Grid 12) := box12112_8_gram234_rightRows.map Grid.ofRows
private theorem box12112_8_gram234_right_eq : splitChild? row12112Orientation.signs box12112_8_gram234_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram234_right := by decide +kernel

private theorem box12112_8_gram235_run : box12112_8_gram234_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram234_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram234_left

private def box12112_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram234_left 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram235_left : Option (Grid 12) := box12112_8_gram235_leftRows.map Grid.ofRows
private theorem box12112_8_gram235_left_eq : splitChild? row12112Orientation.signs box12112_8_gram234_left 0 0 2 3 (67374810569653) false = box12112_8_gram235_left := by decide +kernel

private def box12112_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram234_left 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram235_right : Option (Grid 12) := box12112_8_gram235_rightRows.map Grid.ofRows
private theorem box12112_8_gram235_right_eq : splitChild? row12112Orientation.signs box12112_8_gram234_left 0 0 2 3 (67374810569653) true = box12112_8_gram235_right := by decide +kernel

private def box12112_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram235_left.bind (run row12112Orientation.signs 7 0x92717283b1628652653251322130))).map Grid.toRows)
private def box12112_8_gram236_run0 : Option (Grid 12) := box12112_8_gram236_run0Rows.map Grid.ofRows
private theorem box12112_8_gram236_run0_eq : (box12112_8_gram235_left.bind (run row12112Orientation.signs 7 0x92717283b1628652653251322130)) = box12112_8_gram236_run0 := by decide +kernel

private theorem box12112_8_gram236_run : box12112_8_gram235_left.bind (run row12112Orientation.signs 7 0x92717283b1628652653251322130) = box12112_8_gram236_run0 :=
  box12112_8_gram236_run0_eq

private def box12112_8_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram236_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram236_left : Option (Grid 12) := box12112_8_gram236_leftRows.map Grid.ofRows
private theorem box12112_8_gram236_left_eq : splitChild? row12112Orientation.signs box12112_8_gram236_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram236_left := by decide +kernel

private def box12112_8_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram236_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram236_right : Option (Grid 12) := box12112_8_gram236_rightRows.map Grid.ofRows
private theorem box12112_8_gram236_right_eq : splitChild? row12112Orientation.signs box12112_8_gram236_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram236_right := by decide +kernel

private theorem box12112_8_gram237_run : box12112_8_gram236_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram236_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram236_left

private def box12112_8_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram236_left 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram237_left : Option (Grid 12) := box12112_8_gram237_leftRows.map Grid.ofRows
private theorem box12112_8_gram237_left_eq : splitChild? row12112Orientation.signs box12112_8_gram236_left 0 0 2 8 (-99956054524324) false = box12112_8_gram237_left := by decide +kernel

private def box12112_8_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram236_left 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram237_right : Option (Grid 12) := box12112_8_gram237_rightRows.map Grid.ofRows
private theorem box12112_8_gram237_right_eq : splitChild? row12112Orientation.signs box12112_8_gram236_left 0 0 2 8 (-99956054524324) true = box12112_8_gram237_right := by decide +kernel

private def box12112_8_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram237_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632))).map Grid.toRows)
private def box12112_8_gram238_run0 : Option (Grid 12) := box12112_8_gram238_run0Rows.map Grid.ofRows
private theorem box12112_8_gram238_run0_eq : (box12112_8_gram237_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632)) = box12112_8_gram238_run0 := by decide +kernel

private theorem box12112_8_gram238_run : box12112_8_gram237_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632) = box12112_8_gram238_run0 :=
  box12112_8_gram238_run0_eq

def box12112_8_gram238 : Tree 12 := .close 8 0x82969286928595639582658253828632
private theorem box12112_8_gram238_checked : box12112_8_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram238_run (by decide +kernel)

private def box12112_8_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram237_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632))).map Grid.toRows)
private def box12112_8_gram239_run0 : Option (Grid 12) := box12112_8_gram239_run0Rows.map Grid.ofRows
private theorem box12112_8_gram239_run0_eq : (box12112_8_gram237_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632)) = box12112_8_gram239_run0 := by decide +kernel

private theorem box12112_8_gram239_run : box12112_8_gram237_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632) = box12112_8_gram239_run0 :=
  box12112_8_gram239_run0_eq

def box12112_8_gram239 : Tree 12 := .close 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632
private theorem box12112_8_gram239_checked : box12112_8_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram239_run (by decide +kernel)

def box12112_8_gram237 : Tree 12 := .split 0 0x0 2 8 (-99956054524324) box12112_8_gram238 box12112_8_gram239
private theorem box12112_8_gram237_checked : box12112_8_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram236_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram237_run box12112_8_gram237_left_eq box12112_8_gram237_right_eq box12112_8_gram238_checked box12112_8_gram239_checked

private def box12112_8_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram236_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683863261326032))).map Grid.toRows)
private def box12112_8_gram240_run0 : Option (Grid 12) := box12112_8_gram240_run0Rows.map Grid.ofRows
private theorem box12112_8_gram240_run0_eq : (box12112_8_gram236_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683863261326032)) = box12112_8_gram240_run0 := by decide +kernel

private theorem box12112_8_gram240_run : box12112_8_gram236_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b2767683863261326032) = box12112_8_gram240_run0 :=
  box12112_8_gram240_run0_eq

private def box12112_8_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram240_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram240_left : Option (Grid 12) := box12112_8_gram240_leftRows.map Grid.ofRows
private theorem box12112_8_gram240_left_eq : splitChild? row12112Orientation.signs box12112_8_gram240_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram240_left := by decide +kernel

private def box12112_8_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram240_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram240_right : Option (Grid 12) := box12112_8_gram240_rightRows.map Grid.ofRows
private theorem box12112_8_gram240_right_eq : splitChild? row12112Orientation.signs box12112_8_gram240_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram240_right := by decide +kernel

private def box12112_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram240_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b863b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_8_gram241_run0 : Option (Grid 12) := box12112_8_gram241_run0Rows.map Grid.ofRows
private theorem box12112_8_gram241_run0_eq : (box12112_8_gram240_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b863b563b2636582538291825182b37286328132)) = box12112_8_gram241_run0 := by decide +kernel

private theorem box12112_8_gram241_run : box12112_8_gram240_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b863b563b2636582538291825182b37286328132) = box12112_8_gram241_run0 :=
  box12112_8_gram241_run0_eq

def box12112_8_gram241 : Tree 12 := .close 24 0xb1a5a194b563a1829182b372b172a2519286a8b5a19472837183b873b863b563b2636582538291825182b37286328132
private theorem box12112_8_gram241_checked : box12112_8_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram241_run (by decide +kernel)

private def box12112_8_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram240_right.bind (run row12112Orientation.signs 7 0x8194846164808063918286328132))).map Grid.toRows)
private def box12112_8_gram242_run0 : Option (Grid 12) := box12112_8_gram242_run0Rows.map Grid.ofRows
private theorem box12112_8_gram242_run0_eq : (box12112_8_gram240_right.bind (run row12112Orientation.signs 7 0x8194846164808063918286328132)) = box12112_8_gram242_run0 := by decide +kernel

private theorem box12112_8_gram242_run : box12112_8_gram240_right.bind (run row12112Orientation.signs 7 0x8194846164808063918286328132) = box12112_8_gram242_run0 :=
  box12112_8_gram242_run0_eq

def box12112_8_gram242 : Tree 12 := .close 7 0x8194846164808063918286328132
private theorem box12112_8_gram242_checked : box12112_8_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram242_run (by decide +kernel)

def box12112_8_gram240 : Tree 12 := .split 11 0xb263b372b263b372b263b372b2767683863261326032 2 8 (-99956054524324) box12112_8_gram241 box12112_8_gram242
private theorem box12112_8_gram240_checked : box12112_8_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram236_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram240_run box12112_8_gram240_left_eq box12112_8_gram240_right_eq box12112_8_gram241_checked box12112_8_gram242_checked

def box12112_8_gram236 : Tree 12 := .split 7 0x92717283b1628652653251322130 3 6 (-47583202364906) box12112_8_gram237 box12112_8_gram240
private theorem box12112_8_gram236_checked : box12112_8_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram235_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram236_run box12112_8_gram236_left_eq box12112_8_gram236_right_eq box12112_8_gram237_checked box12112_8_gram240_checked

private def box12112_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram235_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130))).map Grid.toRows)
private def box12112_8_gram243_run0 : Option (Grid 12) := box12112_8_gram243_run0Rows.map Grid.ofRows
private theorem box12112_8_gram243_run0_eq : (box12112_8_gram235_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130)) = box12112_8_gram243_run0 := by decide +kernel

private theorem box12112_8_gram243_run : box12112_8_gram235_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130) = box12112_8_gram243_run0 :=
  box12112_8_gram243_run0_eq

private def box12112_8_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram243_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram243_left : Option (Grid 12) := box12112_8_gram243_leftRows.map Grid.ofRows
private theorem box12112_8_gram243_left_eq : splitChild? row12112Orientation.signs box12112_8_gram243_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram243_left := by decide +kernel

private def box12112_8_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram243_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram243_right : Option (Grid 12) := box12112_8_gram243_rightRows.map Grid.ofRows
private theorem box12112_8_gram243_right_eq : splitChild? row12112Orientation.signs box12112_8_gram243_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram243_right := by decide +kernel

private def box12112_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram243_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_8_gram244_run0 : Option (Grid 12) := box12112_8_gram244_run0Rows.map Grid.ofRows
private theorem box12112_8_gram244_run0_eq : (box12112_8_gram243_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_8_gram244_run0 := by decide +kernel

private theorem box12112_8_gram244_run : box12112_8_gram243_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_8_gram244_run0 :=
  box12112_8_gram244_run0_eq

def box12112_8_gram244 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_8_gram244_checked : box12112_8_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram244_run (by decide +kernel)

private def box12112_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram243_right.bind (run row12112Orientation.signs 3 0x936286526532))).map Grid.toRows)
private def box12112_8_gram245_run0 : Option (Grid 12) := box12112_8_gram245_run0Rows.map Grid.ofRows
private theorem box12112_8_gram245_run0_eq : (box12112_8_gram243_right.bind (run row12112Orientation.signs 3 0x936286526532)) = box12112_8_gram245_run0 := by decide +kernel

private theorem box12112_8_gram245_run : box12112_8_gram243_right.bind (run row12112Orientation.signs 3 0x936286526532) = box12112_8_gram245_run0 :=
  box12112_8_gram245_run0_eq

private def box12112_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram245_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram245_left : Option (Grid 12) := box12112_8_gram245_leftRows.map Grid.ofRows
private theorem box12112_8_gram245_left_eq : splitChild? row12112Orientation.signs box12112_8_gram245_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram245_left := by decide +kernel

private def box12112_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram245_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram245_right : Option (Grid 12) := box12112_8_gram245_rightRows.map Grid.ofRows
private theorem box12112_8_gram245_right_eq : splitChild? row12112Orientation.signs box12112_8_gram245_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram245_right := by decide +kernel

private def box12112_8_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram245_left.bind (run row12112Orientation.signs 5 0x82969285956353828632))).map Grid.toRows)
private def box12112_8_gram246_run0 : Option (Grid 12) := box12112_8_gram246_run0Rows.map Grid.ofRows
private theorem box12112_8_gram246_run0_eq : (box12112_8_gram245_left.bind (run row12112Orientation.signs 5 0x82969285956353828632)) = box12112_8_gram246_run0 := by decide +kernel

private theorem box12112_8_gram246_run : box12112_8_gram245_left.bind (run row12112Orientation.signs 5 0x82969285956353828632) = box12112_8_gram246_run0 :=
  box12112_8_gram246_run0_eq

def box12112_8_gram246 : Tree 12 := .close 5 0x82969285956353828632
private theorem box12112_8_gram246_checked : box12112_8_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram246_run (by decide +kernel)

private def box12112_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram245_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132))).map Grid.toRows)
private def box12112_8_gram247_run0 : Option (Grid 12) := box12112_8_gram247_run0Rows.map Grid.ofRows
private theorem box12112_8_gram247_run0_eq : (box12112_8_gram245_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132)) = box12112_8_gram247_run0 := by decide +kernel

private theorem box12112_8_gram247_run : box12112_8_gram245_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132) = box12112_8_gram247_run0 :=
  box12112_8_gram247_run0_eq

def box12112_8_gram247 : Tree 12 := .close 11 0x63216198816386929271619892867183918286328132
private theorem box12112_8_gram247_checked : box12112_8_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram247_run (by decide +kernel)

def box12112_8_gram245 : Tree 12 := .split 3 0x936286526532 2 8 (-99956054524324) box12112_8_gram246 box12112_8_gram247
private theorem box12112_8_gram245_checked : box12112_8_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram245_run box12112_8_gram245_left_eq box12112_8_gram245_right_eq box12112_8_gram246_checked box12112_8_gram247_checked

def box12112_8_gram243 : Tree 12 := .split 6 0x956292717283726365322130 3 6 (-47583202364906) box12112_8_gram244 box12112_8_gram245
private theorem box12112_8_gram243_checked : box12112_8_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram243_run box12112_8_gram243_left_eq box12112_8_gram243_right_eq box12112_8_gram244_checked box12112_8_gram245_checked

def box12112_8_gram235 : Tree 12 := .split 0 0x0 2 3 (67374810569653) box12112_8_gram236 box12112_8_gram243
private theorem box12112_8_gram235_checked : box12112_8_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram234_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram235_run box12112_8_gram235_left_eq box12112_8_gram235_right_eq box12112_8_gram236_checked box12112_8_gram243_checked

private def box12112_8_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram234_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_8_gram248_run0 : Option (Grid 12) := box12112_8_gram248_run0Rows.map Grid.ofRows
private theorem box12112_8_gram248_run0_eq : (box12112_8_gram234_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_8_gram248_run0 := by decide +kernel

private theorem box12112_8_gram248_run : box12112_8_gram234_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_8_gram248_run0 :=
  box12112_8_gram248_run0_eq

private def box12112_8_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram248_run0 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram248_left : Option (Grid 12) := box12112_8_gram248_leftRows.map Grid.ofRows
private theorem box12112_8_gram248_left_eq : splitChild? row12112Orientation.signs box12112_8_gram248_run0 0 0 2 3 (67374810569653) false = box12112_8_gram248_left := by decide +kernel

private def box12112_8_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram248_run0 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram248_right : Option (Grid 12) := box12112_8_gram248_rightRows.map Grid.ofRows
private theorem box12112_8_gram248_right_eq : splitChild? row12112Orientation.signs box12112_8_gram248_run0 0 0 2 3 (67374810569653) true = box12112_8_gram248_right := by decide +kernel

private def box12112_8_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram248_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130))).map Grid.toRows)
private def box12112_8_gram249_run0 : Option (Grid 12) := box12112_8_gram249_run0Rows.map Grid.ofRows
private theorem box12112_8_gram249_run0_eq : (box12112_8_gram248_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130)) = box12112_8_gram249_run0 := by decide +kernel

private theorem box12112_8_gram249_run : box12112_8_gram248_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130) = box12112_8_gram249_run0 :=
  box12112_8_gram249_run0_eq

def box12112_8_gram249 : Tree 12 := .close 11 0x86424281843143214310421040314381863281322130
private theorem box12112_8_gram249_checked : box12112_8_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram249_run (by decide +kernel)

private def box12112_8_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram248_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130))).map Grid.toRows)
private def box12112_8_gram250_run0 : Option (Grid 12) := box12112_8_gram250_run0Rows.map Grid.ofRows
private theorem box12112_8_gram250_run0_eq : (box12112_8_gram248_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130)) = box12112_8_gram250_run0 := by decide +kernel

private theorem box12112_8_gram250_run : box12112_8_gram248_right.bind (run row12112Orientation.signs 6 0x927142107283718381322130) = box12112_8_gram250_run0 :=
  box12112_8_gram250_run0_eq

private def box12112_8_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram250_run0 0 0 3 6 (-47583202364906) false).map Grid.toRows)
private def box12112_8_gram250_left : Option (Grid 12) := box12112_8_gram250_leftRows.map Grid.ofRows
private theorem box12112_8_gram250_left_eq : splitChild? row12112Orientation.signs box12112_8_gram250_run0 0 0 3 6 (-47583202364906) false = box12112_8_gram250_left := by decide +kernel

private def box12112_8_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram250_run0 0 0 3 6 (-47583202364906) true).map Grid.toRows)
private def box12112_8_gram250_right : Option (Grid 12) := box12112_8_gram250_rightRows.map Grid.ofRows
private theorem box12112_8_gram250_right_eq : splitChild? row12112Orientation.signs box12112_8_gram250_run0 0 0 3 6 (-47583202364906) true = box12112_8_gram250_right := by decide +kernel

private def box12112_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram250_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532))).map Grid.toRows)
private def box12112_8_gram251_run0 : Option (Grid 12) := box12112_8_gram251_run0Rows.map Grid.ofRows
private theorem box12112_8_gram251_run0_eq : (box12112_8_gram250_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532)) = box12112_8_gram251_run0 := by decide +kernel

private theorem box12112_8_gram251_run : box12112_8_gram250_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532) = box12112_8_gram251_run0 :=
  box12112_8_gram251_run0_eq

private def box12112_8_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram251_run0 0 0 2 8 (-76512878925349) false).map Grid.toRows)
private def box12112_8_gram251_left : Option (Grid 12) := box12112_8_gram251_leftRows.map Grid.ofRows
private theorem box12112_8_gram251_left_eq : splitChild? row12112Orientation.signs box12112_8_gram251_run0 0 0 2 8 (-76512878925349) false = box12112_8_gram251_left := by decide +kernel

private def box12112_8_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram251_run0 0 0 2 8 (-76512878925349) true).map Grid.toRows)
private def box12112_8_gram251_right : Option (Grid 12) := box12112_8_gram251_rightRows.map Grid.ofRows
private theorem box12112_8_gram251_right_eq : splitChild? row12112Orientation.signs box12112_8_gram251_run0 0 0 2 8 (-76512878925349) true = box12112_8_gram251_right := by decide +kernel

private def box12112_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram251_left.bind (run row12112Orientation.signs 14 0x96838692936286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_8_gram252_run0 : Option (Grid 12) := box12112_8_gram252_run0Rows.map Grid.ofRows
private theorem box12112_8_gram252_run0_eq : (box12112_8_gram251_left.bind (run row12112Orientation.signs 14 0x96838692936286526598829695869286928595639582658253828632)) = box12112_8_gram252_run0 := by decide +kernel

private theorem box12112_8_gram252_run : box12112_8_gram251_left.bind (run row12112Orientation.signs 14 0x96838692936286526598829695869286928595639582658253828632) = box12112_8_gram252_run0 :=
  box12112_8_gram252_run0_eq

def box12112_8_gram252 : Tree 12 := .close 14 0x96838692936286526598829695869286928595639582658253828632
private theorem box12112_8_gram252_checked : box12112_8_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram252_run (by decide +kernel)

private def box12112_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram251_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632))).map Grid.toRows)
private def box12112_8_gram253_run0 : Option (Grid 12) := box12112_8_gram253_run0Rows.map Grid.ofRows
private theorem box12112_8_gram253_run0_eq : (box12112_8_gram251_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632)) = box12112_8_gram253_run0 := by decide +kernel

private theorem box12112_8_gram253_run : box12112_8_gram251_right.bind (run row12112Orientation.signs 6 0x918491828421928642858632) = box12112_8_gram253_run0 :=
  box12112_8_gram253_run0_eq

def box12112_8_gram253 : Tree 12 := .close 6 0x918491828421928642858632
private theorem box12112_8_gram253_checked : box12112_8_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram253_run (by decide +kernel)

def box12112_8_gram251 : Tree 12 := .split 6 0x936292869263936286326532 2 8 (-76512878925349) box12112_8_gram252 box12112_8_gram253
private theorem box12112_8_gram251_checked : box12112_8_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram251_run box12112_8_gram251_left_eq box12112_8_gram251_right_eq box12112_8_gram252_checked box12112_8_gram253_checked

private def box12112_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram250_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863261326032))).map Grid.toRows)
private def box12112_8_gram254_run0 : Option (Grid 12) := box12112_8_gram254_run0Rows.map Grid.ofRows
private theorem box12112_8_gram254_run0_eq : (box12112_8_gram250_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863261326032)) = box12112_8_gram254_run0 := by decide +kernel

private theorem box12112_8_gram254_run : box12112_8_gram250_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863261326032) = box12112_8_gram254_run0 :=
  box12112_8_gram254_run0_eq

def box12112_8_gram254 : Tree 12 := .close 10 0x6194918484616194918264808063863261326032
private theorem box12112_8_gram254_checked : box12112_8_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram254_run (by decide +kernel)

def box12112_8_gram250 : Tree 12 := .split 6 0x927142107283718381322130 3 6 (-47583202364906) box12112_8_gram251 box12112_8_gram254
private theorem box12112_8_gram250_checked : box12112_8_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram250_run box12112_8_gram250_left_eq box12112_8_gram250_right_eq box12112_8_gram251_checked box12112_8_gram254_checked

def box12112_8_gram248 : Tree 12 := .split 2 0x42858652 2 3 (67374810569653) box12112_8_gram249 box12112_8_gram250
private theorem box12112_8_gram248_checked : box12112_8_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram248_run box12112_8_gram248_left_eq box12112_8_gram248_right_eq box12112_8_gram249_checked box12112_8_gram250_checked

def box12112_8_gram234 : Tree 12 := .split 5 0x61305120506365326032 2 8 (-88234466724836) box12112_8_gram235 box12112_8_gram248
private theorem box12112_8_gram234_checked : box12112_8_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram234_run box12112_8_gram234_left_eq box12112_8_gram234_right_eq box12112_8_gram235_checked box12112_8_gram248_checked

def box12112_8_gram224 : Tree 12 := .split 0 0x0 3 6 (-59632418892745) box12112_8_gram225 box12112_8_gram234
private theorem box12112_8_gram224_checked : box12112_8_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram224_run box12112_8_gram224_left_eq box12112_8_gram224_right_eq box12112_8_gram225_checked box12112_8_gram234_checked

def box12112_8_gram210 : Tree 12 := .split 0 0x0 2 3 (50884853689072) box12112_8_gram211 box12112_8_gram224
private theorem box12112_8_gram210_checked : box12112_8_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram210_run box12112_8_gram210_left_eq box12112_8_gram210_right_eq box12112_8_gram211_checked box12112_8_gram224_checked

private def box12112_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram209_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_8_gram255_run0 : Option (Grid 12) := box12112_8_gram255_run0Rows.map Grid.ofRows
private theorem box12112_8_gram255_run0_eq : (box12112_8_gram209_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_8_gram255_run0 := by decide +kernel

private theorem box12112_8_gram255_run : box12112_8_gram209_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_8_gram255_run0 :=
  box12112_8_gram255_run0_eq

private def box12112_8_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram255_run0 0 0 2 3 (50884853689072) false).map Grid.toRows)
private def box12112_8_gram255_left : Option (Grid 12) := box12112_8_gram255_leftRows.map Grid.ofRows
private theorem box12112_8_gram255_left_eq : splitChild? row12112Orientation.signs box12112_8_gram255_run0 0 0 2 3 (50884853689072) false = box12112_8_gram255_left := by decide +kernel

private def box12112_8_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram255_run0 0 0 2 3 (50884853689072) true).map Grid.toRows)
private def box12112_8_gram255_right : Option (Grid 12) := box12112_8_gram255_rightRows.map Grid.ofRows
private theorem box12112_8_gram255_right_eq : splitChild? row12112Orientation.signs box12112_8_gram255_run0 0 0 2 3 (50884853689072) true = box12112_8_gram255_right := by decide +kernel

private def box12112_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram255_left.bind (run row12112Orientation.signs 16 0x32b7b276768372838263863263b732867683863263b776836382863286526532))).map Grid.toRows)
private def box12112_8_gram256_run0 : Option (Grid 12) := box12112_8_gram256_run0Rows.map Grid.ofRows
private theorem box12112_8_gram256_run0_eq : (box12112_8_gram255_left.bind (run row12112Orientation.signs 16 0x32b7b276768372838263863263b732867683863263b776836382863286526532)) = box12112_8_gram256_run0 := by decide +kernel

private theorem box12112_8_gram256_run : box12112_8_gram255_left.bind (run row12112Orientation.signs 16 0x32b7b276768372838263863263b732867683863263b776836382863286526532) = box12112_8_gram256_run0 :=
  box12112_8_gram256_run0_eq

def box12112_8_gram256 : Tree 12 := .close 16 0x32b7b276768372838263863263b732867683863263b776836382863286526532
private theorem box12112_8_gram256_checked : box12112_8_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram256_run (by decide +kernel)

private def box12112_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram255_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_8_gram257_run0 : Option (Grid 12) := box12112_8_gram257_run0Rows.map Grid.ofRows
private theorem box12112_8_gram257_run0_eq : (box12112_8_gram255_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_8_gram257_run0 := by decide +kernel

private theorem box12112_8_gram257_run : box12112_8_gram255_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_8_gram257_run0 :=
  box12112_8_gram257_run0_eq

def box12112_8_gram257 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_8_gram257_checked : box12112_8_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram257_run (by decide +kernel)

def box12112_8_gram255 : Tree 12 := .split 1 0x4285 2 3 (50884853689072) box12112_8_gram256 box12112_8_gram257
private theorem box12112_8_gram255_checked : box12112_8_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram255_run box12112_8_gram255_left_eq box12112_8_gram255_right_eq box12112_8_gram256_checked box12112_8_gram257_checked

def box12112_8_gram209 : Tree 12 := .split 2 0xb2637263 2 8 (-64791291125861) box12112_8_gram210 box12112_8_gram255
theorem box12112_8_gram209_checked : box12112_8_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram208_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram209_run box12112_8_gram209_left_eq box12112_8_gram209_right_eq box12112_8_gram210_checked box12112_8_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
