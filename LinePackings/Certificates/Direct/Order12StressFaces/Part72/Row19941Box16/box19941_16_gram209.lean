module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_16_gram209_run : box19941_16_gram183_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram183_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram183_right

private def box19941_16_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram183_right 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram209_left : Option (Grid 12) := box19941_16_gram209_leftRows.map Grid.ofRows
private theorem box19941_16_gram209_left_eq : splitChild? row19941Orientation.signs box19941_16_gram183_right 0 0 1 11 (91492429629098) false = box19941_16_gram209_left := by decide +kernel

private def box19941_16_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram183_right 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram209_right : Option (Grid 12) := box19941_16_gram209_rightRows.map Grid.ofRows
private theorem box19941_16_gram209_right_eq : splitChild? row19941Orientation.signs box19941_16_gram183_right 0 0 1 11 (91492429629098) true = box19941_16_gram209_right := by decide +kernel

private def box19941_16_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram209_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_16_gram210_run0 : Option (Grid 12) := box19941_16_gram210_run0Rows.map Grid.ofRows
private theorem box19941_16_gram210_run0_eq : (box19941_16_gram209_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_16_gram210_run0 := by decide +kernel

private theorem box19941_16_gram210_run : box19941_16_gram209_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_16_gram210_run0 :=
  box19941_16_gram210_run0_eq

private def box19941_16_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram210_run0 0 0 4 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram210_left : Option (Grid 12) := box19941_16_gram210_leftRows.map Grid.ofRows
private theorem box19941_16_gram210_left_eq : splitChild? row19941Orientation.signs box19941_16_gram210_run0 0 0 4 11 (91492429629098) false = box19941_16_gram210_left := by decide +kernel

private def box19941_16_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram210_run0 0 0 4 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram210_right : Option (Grid 12) := box19941_16_gram210_rightRows.map Grid.ofRows
private theorem box19941_16_gram210_right_eq : splitChild? row19941Orientation.signs box19941_16_gram210_run0 0 0 4 11 (91492429629098) true = box19941_16_gram210_right := by decide +kernel

private def box19941_16_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram210_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram211_run0 : Option (Grid 12) := box19941_16_gram211_run0Rows.map Grid.ofRows
private theorem box19941_16_gram211_run0_eq : (box19941_16_gram210_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_16_gram211_run0 := by decide +kernel

private theorem box19941_16_gram211_run : box19941_16_gram210_left.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_16_gram211_run0 :=
  box19941_16_gram211_run0_eq

private def box19941_16_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram211_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram211_left : Option (Grid 12) := box19941_16_gram211_leftRows.map Grid.ofRows
private theorem box19941_16_gram211_left_eq : splitChild? row19941Orientation.signs box19941_16_gram211_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram211_left := by decide +kernel

private def box19941_16_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram211_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram211_right : Option (Grid 12) := box19941_16_gram211_rightRows.map Grid.ofRows
private theorem box19941_16_gram211_right_eq : splitChild? row19941Orientation.signs box19941_16_gram211_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram211_right := by decide +kernel

private def box19941_16_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram211_left.bind (run row19941Orientation.signs 3 0x75ba74bab731))).map Grid.toRows)
private def box19941_16_gram212_run0 : Option (Grid 12) := box19941_16_gram212_run0Rows.map Grid.ofRows
private theorem box19941_16_gram212_run0_eq : (box19941_16_gram211_left.bind (run row19941Orientation.signs 3 0x75ba74bab731)) = box19941_16_gram212_run0 := by decide +kernel

private theorem box19941_16_gram212_run : box19941_16_gram211_left.bind (run row19941Orientation.signs 3 0x75ba74bab731) = box19941_16_gram212_run0 :=
  box19941_16_gram212_run0_eq

private def box19941_16_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram212_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram212_left : Option (Grid 12) := box19941_16_gram212_leftRows.map Grid.ofRows
private theorem box19941_16_gram212_left_eq : splitChild? row19941Orientation.signs box19941_16_gram212_run0 0 0 1 11 (79948863757263) false = box19941_16_gram212_left := by decide +kernel

private def box19941_16_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram212_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram212_right : Option (Grid 12) := box19941_16_gram212_rightRows.map Grid.ofRows
private theorem box19941_16_gram212_right_eq : splitChild? row19941Orientation.signs box19941_16_gram212_run0 0 0 1 11 (79948863757263) true = box19941_16_gram212_right := by decide +kernel

private def box19941_16_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram212_left.bind (run row19941Orientation.signs 14 0xb1a7b7a474b1b74174ba71bab75474b175ba74baa5b4a1b4b75454b1))).map Grid.toRows)
private def box19941_16_gram213_run0 : Option (Grid 12) := box19941_16_gram213_run0Rows.map Grid.ofRows
private theorem box19941_16_gram213_run0_eq : (box19941_16_gram212_left.bind (run row19941Orientation.signs 14 0xb1a7b7a474b1b74174ba71bab75474b175ba74baa5b4a1b4b75454b1)) = box19941_16_gram213_run0 := by decide +kernel

private theorem box19941_16_gram213_run : box19941_16_gram212_left.bind (run row19941Orientation.signs 14 0xb1a7b7a474b1b74174ba71bab75474b175ba74baa5b4a1b4b75454b1) = box19941_16_gram213_run0 :=
  box19941_16_gram213_run0_eq

def box19941_16_gram213 : Tree 12 := .close 14 0xb1a7b7a474b1b74174ba71bab75474b175ba74baa5b4a1b4b75454b1
private theorem box19941_16_gram213_checked : box19941_16_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram212_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram213_run (by decide +kernel)

private def box19941_16_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram212_right.bind (run row19941Orientation.signs 32 0x1053536265a76375a674653274b164b150b1b671b74175416370612074ba6175b073605275b150b1b7a1b741703175ba74ba71bab754b073a5b16571705175ba74ba71baa5b4a1b4b652a5b154b1b051b731))).map Grid.toRows)
private def box19941_16_gram214_run0 : Option (Grid 12) := box19941_16_gram214_run0Rows.map Grid.ofRows
private theorem box19941_16_gram214_run0_eq : (box19941_16_gram212_right.bind (run row19941Orientation.signs 32 0x1053536265a76375a674653274b164b150b1b671b74175416370612074ba6175b073605275b150b1b7a1b741703175ba74ba71bab754b073a5b16571705175ba74ba71baa5b4a1b4b652a5b154b1b051b731)) = box19941_16_gram214_run0 := by decide +kernel

private def box19941_16_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram214_run0.bind (run row19941Orientation.signs 9 0x1053536265a76375a674653274b164b150b1))).map Grid.toRows)
private def box19941_16_gram214_run32 : Option (Grid 12) := box19941_16_gram214_run32Rows.map Grid.ofRows
private theorem box19941_16_gram214_run32_eq : (box19941_16_gram214_run0.bind (run row19941Orientation.signs 9 0x1053536265a76375a674653274b164b150b1)) = box19941_16_gram214_run32 := by decide +kernel

private theorem box19941_16_gram214_run : box19941_16_gram212_right.bind (run row19941Orientation.signs 41 0x1053536265a76375a674653274b164b150b1b671b74175416370612074ba6175b073605275b150b1b7a1b741703175ba74ba71bab754b073a5b16571705175ba74ba71baa5b4a1b4b652a5b154b1b051b731) = box19941_16_gram214_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x1053536265a76375a674653274b164b150b1b671b74175416370612074ba6175b073605275b150b1b7a1b741703175ba74ba71bab754b073a5b16571705175ba74ba71baa5b4a1b4b652a5b154b1b051b731 box19941_16_gram214_run0_eq (box19941_16_gram214_run32_eq)

def box19941_16_gram214 : Tree 12 := .close 41 0x1053536265a76375a674653274b164b150b1b671b74175416370612074ba6175b073605275b150b1b7a1b741703175ba74ba71bab754b073a5b16571705175ba74ba71baa5b4a1b4b652a5b154b1b051b731
private theorem box19941_16_gram214_checked : box19941_16_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram212_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram214_run (by decide +kernel)

def box19941_16_gram212 : Tree 12 := .split 3 0x75ba74bab731 1 11 (79948863757263) box19941_16_gram213 box19941_16_gram214
private theorem box19941_16_gram212_checked : box19941_16_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram212_run box19941_16_gram212_left_eq box19941_16_gram212_right_eq box19941_16_gram213_checked box19941_16_gram214_checked

private def box19941_16_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram211_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_16_gram215_run0 : Option (Grid 12) := box19941_16_gram215_run0Rows.map Grid.ofRows
private theorem box19941_16_gram215_run0_eq : (box19941_16_gram211_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_16_gram215_run0 := by decide +kernel

private theorem box19941_16_gram215_run : box19941_16_gram211_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_16_gram215_run0 :=
  box19941_16_gram215_run0_eq

def box19941_16_gram215 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_16_gram215_checked : box19941_16_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram215_run (by decide +kernel)

def box19941_16_gram211 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-91492429629099) box19941_16_gram212 box19941_16_gram215
private theorem box19941_16_gram211_checked : box19941_16_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram211_run box19941_16_gram211_left_eq box19941_16_gram211_right_eq box19941_16_gram212_checked box19941_16_gram215_checked

private def box19941_16_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_16_gram216_run0 : Option (Grid 12) := box19941_16_gram216_run0Rows.map Grid.ofRows
private theorem box19941_16_gram216_run0_eq : (box19941_16_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_16_gram216_run0 := by decide +kernel

private theorem box19941_16_gram216_run : box19941_16_gram210_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_16_gram216_run0 :=
  box19941_16_gram216_run0_eq

private def box19941_16_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram216_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram216_left : Option (Grid 12) := box19941_16_gram216_leftRows.map Grid.ofRows
private theorem box19941_16_gram216_left_eq : splitChild? row19941Orientation.signs box19941_16_gram216_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram216_left := by decide +kernel

private def box19941_16_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram216_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram216_right : Option (Grid 12) := box19941_16_gram216_rightRows.map Grid.ofRows
private theorem box19941_16_gram216_right_eq : splitChild? row19941Orientation.signs box19941_16_gram216_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram216_right := by decide +kernel

private def box19941_16_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram216_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731))).map Grid.toRows)
private def box19941_16_gram217_run0 : Option (Grid 12) := box19941_16_gram217_run0Rows.map Grid.ofRows
private theorem box19941_16_gram217_run0_eq : (box19941_16_gram216_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731)) = box19941_16_gram217_run0 := by decide +kernel

private theorem box19941_16_gram217_run : box19941_16_gram216_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174bab74174bab731) = box19941_16_gram217_run0 :=
  box19941_16_gram217_run0_eq

def box19941_16_gram217 : Tree 12 := .close 8 0xb7a474b1b7a1b74174bab74174bab731
private theorem box19941_16_gram217_checked : box19941_16_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram217_run (by decide +kernel)

private def box19941_16_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram216_right.bind (run row19941Orientation.signs 3 0x21b3b253b231))).map Grid.toRows)
private def box19941_16_gram218_run0 : Option (Grid 12) := box19941_16_gram218_run0Rows.map Grid.ofRows
private theorem box19941_16_gram218_run0_eq : (box19941_16_gram216_right.bind (run row19941Orientation.signs 3 0x21b3b253b231)) = box19941_16_gram218_run0 := by decide +kernel

private theorem box19941_16_gram218_run : box19941_16_gram216_right.bind (run row19941Orientation.signs 3 0x21b3b253b231) = box19941_16_gram218_run0 :=
  box19941_16_gram218_run0_eq

def box19941_16_gram218 : Tree 12 := .close 3 0x21b3b253b231
private theorem box19941_16_gram218_checked : box19941_16_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram216_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram218_run (by decide +kernel)

def box19941_16_gram216 : Tree 12 := .split 1 0xa1b4 3 11 (-91492429629099) box19941_16_gram217 box19941_16_gram218
private theorem box19941_16_gram216_checked : box19941_16_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram216_run box19941_16_gram216_left_eq box19941_16_gram216_right_eq box19941_16_gram217_checked box19941_16_gram218_checked

def box19941_16_gram210 : Tree 12 := .split 1 0xb251 4 11 (91492429629098) box19941_16_gram211 box19941_16_gram216
private theorem box19941_16_gram210_checked : box19941_16_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram210_run box19941_16_gram210_left_eq box19941_16_gram210_right_eq box19941_16_gram211_checked box19941_16_gram216_checked

private def box19941_16_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram209_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731))).map Grid.toRows)
private def box19941_16_gram219_run0 : Option (Grid 12) := box19941_16_gram219_run0Rows.map Grid.ofRows
private theorem box19941_16_gram219_run0_eq : (box19941_16_gram209_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731)) = box19941_16_gram219_run0 := by decide +kernel

private theorem box19941_16_gram219_run : box19941_16_gram209_right.bind (run row19941Orientation.signs 7 0x4351a2b5b25354b1b251b051b731) = box19941_16_gram219_run0 :=
  box19941_16_gram219_run0_eq

private def box19941_16_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram219_run0 0 0 4 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram219_left : Option (Grid 12) := box19941_16_gram219_leftRows.map Grid.ofRows
private theorem box19941_16_gram219_left_eq : splitChild? row19941Orientation.signs box19941_16_gram219_run0 0 0 4 11 (91492429629098) false = box19941_16_gram219_left := by decide +kernel

private def box19941_16_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram219_run0 0 0 4 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram219_right : Option (Grid 12) := box19941_16_gram219_rightRows.map Grid.ofRows
private theorem box19941_16_gram219_right_eq : splitChild? row19941Orientation.signs box19941_16_gram219_run0 0 0 4 11 (91492429629098) true = box19941_16_gram219_right := by decide +kernel

private def box19941_16_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram219_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab75474ba75b470b4b754657174ba75b4b754b07374ba75b470b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a341743043517541a5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram220_run0 : Option (Grid 12) := box19941_16_gram220_run0Rows.map Grid.ofRows
private theorem box19941_16_gram220_run0_eq : (box19941_16_gram219_left.bind (run row19941Orientation.signs 32 0x74bab74174bab74174bab75474ba75b470b4b754657174ba75b4b754b07374ba75b470b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a341743043517541a5b4a1b454b1)) = box19941_16_gram220_run0 := by decide +kernel

private def box19941_16_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram220_run0.bind (run row19941Orientation.signs 6 0x74bab74174bab74174bab754))).map Grid.toRows)
private def box19941_16_gram220_run32 : Option (Grid 12) := box19941_16_gram220_run32Rows.map Grid.ofRows
private theorem box19941_16_gram220_run32_eq : (box19941_16_gram220_run0.bind (run row19941Orientation.signs 6 0x74bab74174bab74174bab754)) = box19941_16_gram220_run32 := by decide +kernel

private theorem box19941_16_gram220_run : box19941_16_gram219_left.bind (run row19941Orientation.signs 38 0x74bab74174bab74174bab75474ba75b470b4b754657174ba75b4b754b07374ba75b470b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a341743043517541a5b4a1b454b1) = box19941_16_gram220_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x74bab74174bab74174bab75474ba75b470b4b754657174ba75b4b754b07374ba75b470b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a341743043517541a5b4a1b454b1 box19941_16_gram220_run0_eq (box19941_16_gram220_run32_eq)

private def box19941_16_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram220_run32 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram220_left : Option (Grid 12) := box19941_16_gram220_leftRows.map Grid.ofRows
private theorem box19941_16_gram220_left_eq : splitChild? row19941Orientation.signs box19941_16_gram220_run32 0 0 3 11 (-91492429629099) false = box19941_16_gram220_left := by decide +kernel

private def box19941_16_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram220_run32 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram220_right : Option (Grid 12) := box19941_16_gram220_rightRows.map Grid.ofRows
private theorem box19941_16_gram220_right_eq : splitChild? row19941Orientation.signs box19941_16_gram220_run32 0 0 3 11 (-91492429629099) true = box19941_16_gram220_right := by decide +kernel

private def box19941_16_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram220_left.bind (run row19941Orientation.signs 32 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1b671b74174bab6a7637575b4b74174bab74174baa674b74174bab74174bab74174bab74174ba6532b7416320612074ba605250b1b74174ba70b3b073b253b741))).map Grid.toRows)
private def box19941_16_gram221_run0 : Option (Grid 12) := box19941_16_gram221_run0Rows.map Grid.ofRows
private theorem box19941_16_gram221_run0_eq : (box19941_16_gram220_left.bind (run row19941Orientation.signs 32 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1b671b74174bab6a7637575b4b74174bab74174baa674b74174bab74174bab74174bab74174ba6532b7416320612074ba605250b1b74174ba70b3b073b253b741)) = box19941_16_gram221_run0 := by decide +kernel

private def box19941_16_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram221_run0.bind (run row19941Orientation.signs 32 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1))).map Grid.toRows)
private def box19941_16_gram221_run32 : Option (Grid 12) := box19941_16_gram221_run32Rows.map Grid.ofRows
private theorem box19941_16_gram221_run32_eq : (box19941_16_gram221_run0.bind (run row19941Orientation.signs 32 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1)) = box19941_16_gram221_run32 := by decide +kernel

private theorem box19941_16_gram221_run : box19941_16_gram220_left.bind (run row19941Orientation.signs 64 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1b671b74174bab6a7637575b4b74174bab74174baa674b74174bab74174bab74174bab74174ba6532b7416320612074ba605250b1b74174ba70b3b073b253b741) = box19941_16_gram221_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1b671b74174bab6a7637575b4b74174bab74174baa674b74174bab74174bab74174bab74174ba6532b7416320612074ba605250b1b74174ba70b3b073b253b741 box19941_16_gram221_run0_eq (box19941_16_gram221_run32_eq)

private def box19941_16_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram221_run32 0 0 1 11 (103035995500932) false).map Grid.toRows)
private def box19941_16_gram221_left : Option (Grid 12) := box19941_16_gram221_leftRows.map Grid.ofRows
private theorem box19941_16_gram221_left_eq : splitChild? row19941Orientation.signs box19941_16_gram221_run32 0 0 1 11 (103035995500932) false = box19941_16_gram221_left := by decide +kernel

private def box19941_16_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram221_run32 0 0 1 11 (103035995500932) true).map Grid.toRows)
private def box19941_16_gram221_right : Option (Grid 12) := box19941_16_gram221_rightRows.map Grid.ofRows
private theorem box19941_16_gram221_right_eq : splitChild? row19941Orientation.signs box19941_16_gram221_run32 0 0 1 11 (103035995500932) true = box19941_16_gram221_right := by decide +kernel

private def box19941_16_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram221_left.bind (run row19941Orientation.signs 32 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b6719761b741b980612074ba71bab6a74296637597b475b4a1b461b460b4a674917487b3807390626052653264b154b192b142b190b150b140b1b671b051b7419041))).map Grid.toRows)
private def box19941_16_gram222_run0 : Option (Grid 12) := box19941_16_gram222_run0Rows.map Grid.ofRows
private theorem box19941_16_gram222_run0_eq : (box19941_16_gram221_left.bind (run row19941Orientation.signs 32 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b6719761b741b980612074ba71bab6a74296637597b475b4a1b461b460b4a674917487b3807390626052653264b154b192b142b190b150b140b1b671b051b7419041)) = box19941_16_gram222_run0 := by decide +kernel

private def box19941_16_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram222_run0.bind (run row19941Orientation.signs 25 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b671))).map Grid.toRows)
private def box19941_16_gram222_run32 : Option (Grid 12) := box19941_16_gram222_run32Rows.map Grid.ofRows
private theorem box19941_16_gram222_run32_eq : (box19941_16_gram222_run0.bind (run row19941Orientation.signs 25 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b671)) = box19941_16_gram222_run32 := by decide +kernel

private theorem box19941_16_gram222_run : box19941_16_gram221_left.bind (run row19941Orientation.signs 57 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b6719761b741b980612074ba71bab6a74296637597b475b4a1b461b460b4a674917487b3807390626052653264b154b192b142b190b150b140b1b671b051b7419041) = box19941_16_gram222_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b6719761b741b980612074ba71bab6a74296637597b475b4a1b461b460b4a674917487b3807390626052653264b154b192b142b190b150b140b1b671b051b7419041 box19941_16_gram222_run0_eq (box19941_16_gram222_run32_eq)

def box19941_16_gram222 : Tree 12 := .close 57 0xb632b291b961926163b0b980213061203210b6a7219661b460b4a67492749174807390626152b632653264b192b190b1b6719761b741b980612074ba71bab6a74296637597b475b4a1b461b460b4a674917487b3807390626052653264b154b192b142b190b150b140b1b671b051b7419041
private theorem box19941_16_gram222_checked : box19941_16_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram221_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram222_run (by decide +kernel)

private def box19941_16_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram221_right.bind (run row19941Orientation.signs 29 0xb1a5a16561b4a563b653a6536152653264b063b0b6a7a3756375b073a6536052b6326532a5b1637575b4a1b4653254b150b1b671b051b741b341))).map Grid.toRows)
private def box19941_16_gram223_run0 : Option (Grid 12) := box19941_16_gram223_run0Rows.map Grid.ofRows
private theorem box19941_16_gram223_run0_eq : (box19941_16_gram221_right.bind (run row19941Orientation.signs 29 0xb1a5a16561b4a563b653a6536152653264b063b0b6a7a3756375b073a6536052b6326532a5b1637575b4a1b4653254b150b1b671b051b741b341)) = box19941_16_gram223_run0 := by decide +kernel

private theorem box19941_16_gram223_run : box19941_16_gram221_right.bind (run row19941Orientation.signs 29 0xb1a5a16561b4a563b653a6536152653264b063b0b6a7a3756375b073a6536052b6326532a5b1637575b4a1b4653254b150b1b671b051b741b341) = box19941_16_gram223_run0 :=
  box19941_16_gram223_run0_eq

def box19941_16_gram223 : Tree 12 := .close 29 0xb1a5a16561b4a563b653a6536152653264b063b0b6a7a3756375b073a6536052b6326532a5b1637575b4a1b4653254b150b1b671b051b741b341
private theorem box19941_16_gram223_checked : box19941_16_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram223_run (by decide +kernel)

def box19941_16_gram221 : Tree 12 := .split 64 0x74bab6a7637597b475b4b974a674917487b36152653264b1b74174bab6a7637597b475b491a4a974a6746532b74164b074bab6a7637575b4a6746153653264b1b671b74174bab6a7637575b4b74174bab74174baa674b74174bab74174bab74174bab74174ba6532b7416320612074ba605250b1b74174ba70b3b073b253b741 1 11 (103035995500932) box19941_16_gram222 box19941_16_gram223
private theorem box19941_16_gram221_checked : box19941_16_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram220_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram221_run box19941_16_gram221_left_eq box19941_16_gram221_right_eq box19941_16_gram222_checked box19941_16_gram223_checked

private def box19941_16_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram220_right.bind (run row19941Orientation.signs 23 0x30626352605250212130321065a721b575b4a5b3a653b253536265326320321074ba21b5a37575b4a5b3b253b741))).map Grid.toRows)
private def box19941_16_gram224_run0 : Option (Grid 12) := box19941_16_gram224_run0Rows.map Grid.ofRows
private theorem box19941_16_gram224_run0_eq : (box19941_16_gram220_right.bind (run row19941Orientation.signs 23 0x30626352605250212130321065a721b575b4a5b3a653b253536265326320321074ba21b5a37575b4a5b3b253b741)) = box19941_16_gram224_run0 := by decide +kernel

private theorem box19941_16_gram224_run : box19941_16_gram220_right.bind (run row19941Orientation.signs 23 0x30626352605250212130321065a721b575b4a5b3a653b253536265326320321074ba21b5a37575b4a5b3b253b741) = box19941_16_gram224_run0 :=
  box19941_16_gram224_run0_eq

def box19941_16_gram224 : Tree 12 := .close 23 0x30626352605250212130321065a721b575b4a5b3a653b253536265326320321074ba21b5a37575b4a5b3b253b741
private theorem box19941_16_gram224_checked : box19941_16_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram220_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram224_run (by decide +kernel)

def box19941_16_gram220 : Tree 12 := .split 38 0x74bab74174bab74174bab75474ba75b470b4b754657174ba75b4b754b07374ba75b470b4b75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a341743043517541a5b4a1b454b1 3 11 (-91492429629099) box19941_16_gram221 box19941_16_gram224
private theorem box19941_16_gram220_checked : box19941_16_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram219_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram220_run box19941_16_gram220_left_eq box19941_16_gram220_right_eq box19941_16_gram221_checked box19941_16_gram224_checked

private def box19941_16_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram219_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4))).map Grid.toRows)
private def box19941_16_gram225_run0 : Option (Grid 12) := box19941_16_gram225_run0Rows.map Grid.ofRows
private theorem box19941_16_gram225_run0_eq : (box19941_16_gram219_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4)) = box19941_16_gram225_run0 := by decide +kernel

private theorem box19941_16_gram225_run : box19941_16_gram219_right.bind (run row19941Orientation.signs 2 0xa5b4a1b4) = box19941_16_gram225_run0 :=
  box19941_16_gram225_run0_eq

private def box19941_16_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram225_run0 0 0 3 11 (-91492429629099) false).map Grid.toRows)
private def box19941_16_gram225_left : Option (Grid 12) := box19941_16_gram225_leftRows.map Grid.ofRows
private theorem box19941_16_gram225_left_eq : splitChild? row19941Orientation.signs box19941_16_gram225_run0 0 0 3 11 (-91492429629099) false = box19941_16_gram225_left := by decide +kernel

private def box19941_16_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram225_run0 0 0 3 11 (-91492429629099) true).map Grid.toRows)
private def box19941_16_gram225_right : Option (Grid 12) := box19941_16_gram225_rightRows.map Grid.ofRows
private theorem box19941_16_gram225_right_eq : splitChild? row19941Orientation.signs box19941_16_gram225_run0 0 0 3 11 (-91492429629099) true = box19941_16_gram225_right := by decide +kernel

private def box19941_16_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram225_left.bind (run row19941Orientation.signs 32 0x7291976192617261612061b9b6a7219661b460b4b974b674a674917461526052653292b150b1b74164b074ba63b8b6a764a797b491a4b974a974a674b073b671b741703174bab7a170816571b74174ba71ba81b3b731))).map Grid.toRows)
private def box19941_16_gram226_run0 : Option (Grid 12) := box19941_16_gram226_run0Rows.map Grid.ofRows
private theorem box19941_16_gram226_run0_eq : (box19941_16_gram225_left.bind (run row19941Orientation.signs 32 0x7291976192617261612061b9b6a7219661b460b4b974b674a674917461526052653292b150b1b74164b074ba63b8b6a764a797b491a4b974a974a674b073b671b741703174bab7a170816571b74174ba71ba81b3b731)) = box19941_16_gram226_run0 := by decide +kernel

private def box19941_16_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram226_run0.bind (run row19941Orientation.signs 11 0x7291976192617261612061b9b6a7219661b460b4b974))).map Grid.toRows)
private def box19941_16_gram226_run32 : Option (Grid 12) := box19941_16_gram226_run32Rows.map Grid.ofRows
private theorem box19941_16_gram226_run32_eq : (box19941_16_gram226_run0.bind (run row19941Orientation.signs 11 0x7291976192617261612061b9b6a7219661b460b4b974)) = box19941_16_gram226_run32 := by decide +kernel

private theorem box19941_16_gram226_run : box19941_16_gram225_left.bind (run row19941Orientation.signs 43 0x7291976192617261612061b9b6a7219661b460b4b974b674a674917461526052653292b150b1b74164b074ba63b8b6a764a797b491a4b974a974a674b073b671b741703174bab7a170816571b74174ba71ba81b3b731) = box19941_16_gram226_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x7291976192617261612061b9b6a7219661b460b4b974b674a674917461526052653292b150b1b74164b074ba63b8b6a764a797b491a4b974a974a674b073b671b741703174bab7a170816571b74174ba71ba81b3b731 box19941_16_gram226_run0_eq (box19941_16_gram226_run32_eq)

def box19941_16_gram226 : Tree 12 := .close 43 0x7291976192617261612061b9b6a7219661b460b4b974b674a674917461526052653292b150b1b74164b074ba63b8b6a764a797b491a4b974a974a674b073b671b741703174bab7a170816571b74174ba71ba81b3b731
private theorem box19941_16_gram226_checked : box19941_16_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram226_run (by decide +kernel)

private def box19941_16_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram225_right.bind (run row19941Orientation.signs 26 0x21baa27672b3a653b253725353626532a2b1753121306320321021b5a5b3b253536260526532502121306320321021b5a354b253))).map Grid.toRows)
private def box19941_16_gram227_run0 : Option (Grid 12) := box19941_16_gram227_run0Rows.map Grid.ofRows
private theorem box19941_16_gram227_run0_eq : (box19941_16_gram225_right.bind (run row19941Orientation.signs 26 0x21baa27672b3a653b253725353626532a2b1753121306320321021b5a5b3b253536260526532502121306320321021b5a354b253)) = box19941_16_gram227_run0 := by decide +kernel

private theorem box19941_16_gram227_run : box19941_16_gram225_right.bind (run row19941Orientation.signs 26 0x21baa27672b3a653b253725353626532a2b1753121306320321021b5a5b3b253536260526532502121306320321021b5a354b253) = box19941_16_gram227_run0 :=
  box19941_16_gram227_run0_eq

def box19941_16_gram227 : Tree 12 := .close 26 0x21baa27672b3a653b253725353626532a2b1753121306320321021b5a5b3b253536260526532502121306320321021b5a354b253
private theorem box19941_16_gram227_checked : box19941_16_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram227_run (by decide +kernel)

def box19941_16_gram225 : Tree 12 := .split 2 0xa5b4a1b4 3 11 (-91492429629099) box19941_16_gram226 box19941_16_gram227
private theorem box19941_16_gram225_checked : box19941_16_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram225_run box19941_16_gram225_left_eq box19941_16_gram225_right_eq box19941_16_gram226_checked box19941_16_gram227_checked

def box19941_16_gram219 : Tree 12 := .split 7 0x4351a2b5b25354b1b251b051b731 4 11 (91492429629098) box19941_16_gram220 box19941_16_gram225
private theorem box19941_16_gram219_checked : box19941_16_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram209_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram219_run box19941_16_gram219_left_eq box19941_16_gram219_right_eq box19941_16_gram220_checked box19941_16_gram225_checked

def box19941_16_gram209 : Tree 12 := .split 0 0x0 1 11 (91492429629098) box19941_16_gram210 box19941_16_gram219
theorem box19941_16_gram209_checked : box19941_16_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram183_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram209_run box19941_16_gram209_left_eq box19941_16_gram209_right_eq box19941_16_gram210_checked box19941_16_gram219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
