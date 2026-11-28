module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram211_run : box19941_26_gram210_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram210_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram210_left

private def box19941_26_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram210_left 0 0 3 11 (-72955536047273) false).map Grid.toRows)
private def box19941_26_gram211_left : Option (Grid 12) := box19941_26_gram211_leftRows.map Grid.ofRows
private theorem box19941_26_gram211_left_eq : splitChild? row19941Orientation.signs box19941_26_gram210_left 0 0 3 11 (-72955536047273) false = box19941_26_gram211_left := by decide +kernel

private def box19941_26_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram210_left 0 0 3 11 (-72955536047273) true).map Grid.toRows)
private def box19941_26_gram211_right : Option (Grid 12) := box19941_26_gram211_rightRows.map Grid.ofRows
private theorem box19941_26_gram211_right_eq : splitChild? row19941Orientation.signs box19941_26_gram210_left 0 0 3 11 (-72955536047273) true = box19941_26_gram211_right := by decide +kernel

private theorem box19941_26_gram212_run : box19941_26_gram211_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram211_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram211_left

private def box19941_26_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram211_left 0 0 4 11 (72955536047272) false).map Grid.toRows)
private def box19941_26_gram212_left : Option (Grid 12) := box19941_26_gram212_leftRows.map Grid.ofRows
private theorem box19941_26_gram212_left_eq : splitChild? row19941Orientation.signs box19941_26_gram211_left 0 0 4 11 (72955536047272) false = box19941_26_gram212_left := by decide +kernel

private def box19941_26_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram211_left 0 0 4 11 (72955536047272) true).map Grid.toRows)
private def box19941_26_gram212_right : Option (Grid 12) := box19941_26_gram212_rightRows.map Grid.ofRows
private theorem box19941_26_gram212_right_eq : splitChild? row19941Orientation.signs box19941_26_gram211_left 0 0 4 11 (72955536047272) true = box19941_26_gram212_right := by decide +kernel

private theorem box19941_26_gram213_run : box19941_26_gram212_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram212_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram212_left

private def box19941_26_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram212_left 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram213_left : Option (Grid 12) := box19941_26_gram213_leftRows.map Grid.ofRows
private theorem box19941_26_gram213_left_eq : splitChild? row19941Orientation.signs box19941_26_gram212_left 0 0 1 11 (50318914074800) false = box19941_26_gram213_left := by decide +kernel

private def box19941_26_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram212_left 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram213_right : Option (Grid 12) := box19941_26_gram213_rightRows.map Grid.ofRows
private theorem box19941_26_gram213_right_eq : splitChild? row19941Orientation.signs box19941_26_gram212_left 0 0 1 11 (50318914074800) true = box19941_26_gram213_right := by decide +kernel

private def box19941_26_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram213_left.bind (run row19941Orientation.signs 5 0x40b1b052b031b251b051))).map Grid.toRows)
private def box19941_26_gram214_run0 : Option (Grid 12) := box19941_26_gram214_run0Rows.map Grid.ofRows
private theorem box19941_26_gram214_run0_eq : (box19941_26_gram213_left.bind (run row19941Orientation.signs 5 0x40b1b052b031b251b051)) = box19941_26_gram214_run0 := by decide +kernel

private theorem box19941_26_gram214_run : box19941_26_gram213_left.bind (run row19941Orientation.signs 5 0x40b1b052b031b251b051) = box19941_26_gram214_run0 :=
  box19941_26_gram214_run0_eq

private def box19941_26_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram214_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram214_left : Option (Grid 12) := box19941_26_gram214_leftRows.map Grid.ofRows
private theorem box19941_26_gram214_left_eq : splitChild? row19941Orientation.signs box19941_26_gram214_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram214_left := by decide +kernel

private def box19941_26_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram214_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram214_right : Option (Grid 12) := box19941_26_gram214_rightRows.map Grid.ofRows
private theorem box19941_26_gram214_right_eq : splitChild? row19941Orientation.signs box19941_26_gram214_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram214_right := by decide +kernel

private theorem box19941_26_gram215_run : box19941_26_gram214_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram214_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram214_left

private def box19941_26_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram214_left 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram215_left : Option (Grid 12) := box19941_26_gram215_leftRows.map Grid.ofRows
private theorem box19941_26_gram215_left_eq : splitChild? row19941Orientation.signs box19941_26_gram214_left 0 0 4 11 (50318914074800) false = box19941_26_gram215_left := by decide +kernel

private def box19941_26_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram214_left 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram215_right : Option (Grid 12) := box19941_26_gram215_rightRows.map Grid.ofRows
private theorem box19941_26_gram215_right_eq : splitChild? row19941Orientation.signs box19941_26_gram214_left 0 0 4 11 (50318914074800) true = box19941_26_gram215_right := by decide +kernel

private theorem box19941_26_gram216_run : box19941_26_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram215_left

private def box19941_26_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram215_left 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram216_left : Option (Grid 12) := box19941_26_gram216_leftRows.map Grid.ofRows
private theorem box19941_26_gram216_left_eq : splitChild? row19941Orientation.signs box19941_26_gram215_left 0 0 1 11 (39000603088564) false = box19941_26_gram216_left := by decide +kernel

private def box19941_26_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram215_left 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram216_right : Option (Grid 12) := box19941_26_gram216_rightRows.map Grid.ofRows
private theorem box19941_26_gram216_right_eq : splitChild? row19941Orientation.signs box19941_26_gram215_left 0 0 1 11 (39000603088564) true = box19941_26_gram216_right := by decide +kernel

private def box19941_26_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram216_left.bind (run row19941Orientation.signs 29 0x52b3b253536232102153536232102153536221b032102153b052653221b063203210b2532153b05260525341b21050b4b05254b143b1b031b210))).map Grid.toRows)
private def box19941_26_gram217_run0 : Option (Grid 12) := box19941_26_gram217_run0Rows.map Grid.ofRows
private theorem box19941_26_gram217_run0_eq : (box19941_26_gram216_left.bind (run row19941Orientation.signs 29 0x52b3b253536232102153536232102153536221b032102153b052653221b063203210b2532153b05260525341b21050b4b05254b143b1b031b210)) = box19941_26_gram217_run0 := by decide +kernel

private theorem box19941_26_gram217_run : box19941_26_gram216_left.bind (run row19941Orientation.signs 29 0x52b3b253536232102153536232102153536221b032102153b052653221b063203210b2532153b05260525341b21050b4b05254b143b1b031b210) = box19941_26_gram217_run0 :=
  box19941_26_gram217_run0_eq

def box19941_26_gram217 : Tree 12 := .close 29 0x52b3b253536232102153536232102153536221b032102153b052653221b063203210b2532153b05260525341b21050b4b05254b143b1b031b210
private theorem box19941_26_gram217_checked : box19941_26_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram217_run (by decide +kernel)

private def box19941_26_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram216_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1))).map Grid.toRows)
private def box19941_26_gram218_run0 : Option (Grid 12) := box19941_26_gram218_run0Rows.map Grid.ofRows
private theorem box19941_26_gram218_run0_eq : (box19941_26_gram216_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1)) = box19941_26_gram218_run0 := by decide +kernel

private theorem box19941_26_gram218_run : box19941_26_gram216_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1) = box19941_26_gram218_run0 :=
  box19941_26_gram218_run0_eq

def box19941_26_gram218 : Tree 12 := .close 8 0xb453b45143515341543143b554b143b1
private theorem box19941_26_gram218_checked : box19941_26_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram216_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram218_run (by decide +kernel)

def box19941_26_gram216 : Tree 12 := .split 0 0x0 1 11 (39000603088564) box19941_26_gram217 box19941_26_gram218
private theorem box19941_26_gram216_checked : box19941_26_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram216_run box19941_26_gram216_left_eq box19941_26_gram216_right_eq box19941_26_gram217_checked box19941_26_gram218_checked

private def box19941_26_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram215_right.bind (run row19941Orientation.signs 1 0x43b0))).map Grid.toRows)
private def box19941_26_gram219_run0 : Option (Grid 12) := box19941_26_gram219_run0Rows.map Grid.ofRows
private theorem box19941_26_gram219_run0_eq : (box19941_26_gram215_right.bind (run row19941Orientation.signs 1 0x43b0)) = box19941_26_gram219_run0 := by decide +kernel

private theorem box19941_26_gram219_run : box19941_26_gram215_right.bind (run row19941Orientation.signs 1 0x43b0) = box19941_26_gram219_run0 :=
  box19941_26_gram219_run0_eq

private def box19941_26_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram219_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram219_left : Option (Grid 12) := box19941_26_gram219_leftRows.map Grid.ofRows
private theorem box19941_26_gram219_left_eq : splitChild? row19941Orientation.signs box19941_26_gram219_run0 0 0 1 11 (39000603088564) false = box19941_26_gram219_left := by decide +kernel

private def box19941_26_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram219_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram219_right : Option (Grid 12) := box19941_26_gram219_rightRows.map Grid.ofRows
private theorem box19941_26_gram219_right_eq : splitChild? row19941Orientation.signs box19941_26_gram219_run0 0 0 1 11 (39000603088564) true = box19941_26_gram219_right := by decide +kernel

private def box19941_26_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram219_left.bind (run row19941Orientation.signs 31 0x52b3b253536232102153536232102153536221b0321021535362b0523210215321b03210b253b0526532657121b063206120b210b052605250b1b031b210))).map Grid.toRows)
private def box19941_26_gram220_run0 : Option (Grid 12) := box19941_26_gram220_run0Rows.map Grid.ofRows
private theorem box19941_26_gram220_run0_eq : (box19941_26_gram219_left.bind (run row19941Orientation.signs 31 0x52b3b253536232102153536232102153536221b0321021535362b0523210215321b03210b253b0526532657121b063206120b210b052605250b1b031b210)) = box19941_26_gram220_run0 := by decide +kernel

private theorem box19941_26_gram220_run : box19941_26_gram219_left.bind (run row19941Orientation.signs 31 0x52b3b253536232102153536232102153536221b0321021535362b0523210215321b03210b253b0526532657121b063206120b210b052605250b1b031b210) = box19941_26_gram220_run0 :=
  box19941_26_gram220_run0_eq

def box19941_26_gram220 : Tree 12 := .close 31 0x52b3b253536232102153536232102153536221b0321021535362b0523210215321b03210b253b0526532657121b063206120b210b052605250b1b031b210
private theorem box19941_26_gram220_checked : box19941_26_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram219_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram220_run (by decide +kernel)

private def box19941_26_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram219_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1))).map Grid.toRows)
private def box19941_26_gram221_run0 : Option (Grid 12) := box19941_26_gram221_run0Rows.map Grid.ofRows
private theorem box19941_26_gram221_run0_eq : (box19941_26_gram219_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1)) = box19941_26_gram221_run0 := by decide +kernel

private theorem box19941_26_gram221_run : box19941_26_gram219_right.bind (run row19941Orientation.signs 8 0xb453b45143515341543143b554b143b1) = box19941_26_gram221_run0 :=
  box19941_26_gram221_run0_eq

def box19941_26_gram221 : Tree 12 := .close 8 0xb453b45143515341543143b554b143b1
private theorem box19941_26_gram221_checked : box19941_26_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram219_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram221_run (by decide +kernel)

def box19941_26_gram219 : Tree 12 := .split 1 0x43b0 1 11 (39000603088564) box19941_26_gram220 box19941_26_gram221
private theorem box19941_26_gram219_checked : box19941_26_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram219_run box19941_26_gram219_left_eq box19941_26_gram219_right_eq box19941_26_gram220_checked box19941_26_gram221_checked

def box19941_26_gram215 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram216 box19941_26_gram219
private theorem box19941_26_gram215_checked : box19941_26_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram215_run box19941_26_gram215_left_eq box19941_26_gram215_right_eq box19941_26_gram216_checked box19941_26_gram219_checked

private def box19941_26_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram214_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_26_gram222_run0 : Option (Grid 12) := box19941_26_gram222_run0Rows.map Grid.ofRows
private theorem box19941_26_gram222_run0_eq : (box19941_26_gram214_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_26_gram222_run0 := by decide +kernel

private theorem box19941_26_gram222_run : box19941_26_gram214_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_26_gram222_run0 :=
  box19941_26_gram222_run0_eq

def box19941_26_gram222 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_26_gram222_checked : box19941_26_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram222_run (by decide +kernel)

def box19941_26_gram214 : Tree 12 := .split 5 0x40b1b052b031b251b051 3 11 (-95592158019745) box19941_26_gram215 box19941_26_gram222
private theorem box19941_26_gram214_checked : box19941_26_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram214_run box19941_26_gram214_left_eq box19941_26_gram214_right_eq box19941_26_gram215_checked box19941_26_gram222_checked

private def box19941_26_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram213_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram223_run0 : Option (Grid 12) := box19941_26_gram223_run0Rows.map Grid.ofRows
private theorem box19941_26_gram223_run0_eq : (box19941_26_gram213_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram223_run0 := by decide +kernel

private theorem box19941_26_gram223_run : box19941_26_gram213_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram223_run0 :=
  box19941_26_gram223_run0_eq

private def box19941_26_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram223_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram223_left : Option (Grid 12) := box19941_26_gram223_leftRows.map Grid.ofRows
private theorem box19941_26_gram223_left_eq : splitChild? row19941Orientation.signs box19941_26_gram223_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram223_left := by decide +kernel

private def box19941_26_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram223_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram223_right : Option (Grid 12) := box19941_26_gram223_rightRows.map Grid.ofRows
private theorem box19941_26_gram223_right_eq : splitChild? row19941Orientation.signs box19941_26_gram223_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram223_right := by decide +kernel

private theorem box19941_26_gram224_run : box19941_26_gram223_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram223_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram223_left

private def box19941_26_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram223_left 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram224_left : Option (Grid 12) := box19941_26_gram224_leftRows.map Grid.ofRows
private theorem box19941_26_gram224_left_eq : splitChild? row19941Orientation.signs box19941_26_gram223_left 0 0 4 11 (50318914074800) false = box19941_26_gram224_left := by decide +kernel

private def box19941_26_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram223_left 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram224_right : Option (Grid 12) := box19941_26_gram224_rightRows.map Grid.ofRows
private theorem box19941_26_gram224_right_eq : splitChild? row19941Orientation.signs box19941_26_gram223_left 0 0 4 11 (50318914074800) true = box19941_26_gram224_right := by decide +kernel

private def box19941_26_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram224_left.bind (run row19941Orientation.signs 24 0x2153b65260526532b67163206120b210605265326520b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1))).map Grid.toRows)
private def box19941_26_gram225_run0 : Option (Grid 12) := box19941_26_gram225_run0Rows.map Grid.ofRows
private theorem box19941_26_gram225_run0_eq : (box19941_26_gram224_left.bind (run row19941Orientation.signs 24 0x2153b65260526532b67163206120b210605265326520b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1)) = box19941_26_gram225_run0 := by decide +kernel

private theorem box19941_26_gram225_run : box19941_26_gram224_left.bind (run row19941Orientation.signs 24 0x2153b65260526532b67163206120b210605265326520b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1) = box19941_26_gram225_run0 :=
  box19941_26_gram225_run0_eq

private def box19941_26_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram225_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram225_left : Option (Grid 12) := box19941_26_gram225_leftRows.map Grid.ofRows
private theorem box19941_26_gram225_left_eq : splitChild? row19941Orientation.signs box19941_26_gram225_run0 0 0 1 11 (61637225061036) false = box19941_26_gram225_left := by decide +kernel

private def box19941_26_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram225_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram225_right : Option (Grid 12) := box19941_26_gram225_rightRows.map Grid.ofRows
private theorem box19941_26_gram225_right_eq : splitChild? row19941Orientation.signs box19941_26_gram225_run0 0 0 1 11 (61637225061036) true = box19941_26_gram225_right := by decide +kernel

private def box19941_26_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram225_left.bind (run row19941Orientation.signs 4 0x54b3b45354b143b1))).map Grid.toRows)
private def box19941_26_gram226_run0 : Option (Grid 12) := box19941_26_gram226_run0Rows.map Grid.ofRows
private theorem box19941_26_gram226_run0_eq : (box19941_26_gram225_left.bind (run row19941Orientation.signs 4 0x54b3b45354b143b1)) = box19941_26_gram226_run0 := by decide +kernel

private theorem box19941_26_gram226_run : box19941_26_gram225_left.bind (run row19941Orientation.signs 4 0x54b3b45354b143b1) = box19941_26_gram226_run0 :=
  box19941_26_gram226_run0_eq

def box19941_26_gram226 : Tree 12 := .close 4 0x54b3b45354b143b1
private theorem box19941_26_gram226_checked : box19941_26_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram226_run (by decide +kernel)

private def box19941_26_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram225_right.bind (run row19941Orientation.signs 13 0x53626540531054b36052653254b150b140b1b03164b063203210))).map Grid.toRows)
private def box19941_26_gram227_run0 : Option (Grid 12) := box19941_26_gram227_run0Rows.map Grid.ofRows
private theorem box19941_26_gram227_run0_eq : (box19941_26_gram225_right.bind (run row19941Orientation.signs 13 0x53626540531054b36052653254b150b140b1b03164b063203210)) = box19941_26_gram227_run0 := by decide +kernel

private theorem box19941_26_gram227_run : box19941_26_gram225_right.bind (run row19941Orientation.signs 13 0x53626540531054b36052653254b150b140b1b03164b063203210) = box19941_26_gram227_run0 :=
  box19941_26_gram227_run0_eq

def box19941_26_gram227 : Tree 12 := .close 13 0x53626540531054b36052653254b150b140b1b03164b063203210
private theorem box19941_26_gram227_checked : box19941_26_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram227_run (by decide +kernel)

def box19941_26_gram225 : Tree 12 := .split 24 0x2153b65260526532b67163206120b210605265326520b7a350b140b153415431b031a3b450b4b04343b1435143ba54b1 1 11 (61637225061036) box19941_26_gram226 box19941_26_gram227
private theorem box19941_26_gram225_checked : box19941_26_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram225_run box19941_26_gram225_left_eq box19941_26_gram225_right_eq box19941_26_gram226_checked box19941_26_gram227_checked

private def box19941_26_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram228_run0 : Option (Grid 12) := box19941_26_gram228_run0Rows.map Grid.ofRows
private theorem box19941_26_gram228_run0_eq : (box19941_26_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram228_run0 := by decide +kernel

private theorem box19941_26_gram228_run : box19941_26_gram224_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram228_run0 :=
  box19941_26_gram228_run0_eq

private def box19941_26_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram228_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram228_left : Option (Grid 12) := box19941_26_gram228_leftRows.map Grid.ofRows
private theorem box19941_26_gram228_left_eq : splitChild? row19941Orientation.signs box19941_26_gram228_run0 0 0 1 11 (61637225061036) false = box19941_26_gram228_left := by decide +kernel

private def box19941_26_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram228_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram228_right : Option (Grid 12) := box19941_26_gram228_rightRows.map Grid.ofRows
private theorem box19941_26_gram228_right_eq : splitChild? row19941Orientation.signs box19941_26_gram228_run0 0 0 1 11 (61637225061036) true = box19941_26_gram228_right := by decide +kernel

private def box19941_26_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram228_left.bind (run row19941Orientation.signs 7 0x43b554b343b143ba43b554b1a3b1))).map Grid.toRows)
private def box19941_26_gram229_run0 : Option (Grid 12) := box19941_26_gram229_run0Rows.map Grid.ofRows
private theorem box19941_26_gram229_run0_eq : (box19941_26_gram228_left.bind (run row19941Orientation.signs 7 0x43b554b343b143ba43b554b1a3b1)) = box19941_26_gram229_run0 := by decide +kernel

private theorem box19941_26_gram229_run : box19941_26_gram228_left.bind (run row19941Orientation.signs 7 0x43b554b343b143ba43b554b1a3b1) = box19941_26_gram229_run0 :=
  box19941_26_gram229_run0_eq

def box19941_26_gram229 : Tree 12 := .close 7 0x43b554b343b143ba43b554b1a3b1
private theorem box19941_26_gram229_checked : box19941_26_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram229_run (by decide +kernel)

private def box19941_26_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram228_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram230_run0 : Option (Grid 12) := box19941_26_gram230_run0Rows.map Grid.ofRows
private theorem box19941_26_gram230_run0_eq : (box19941_26_gram228_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram230_run0 := by decide +kernel

private theorem box19941_26_gram230_run : box19941_26_gram228_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram230_run0 :=
  box19941_26_gram230_run0_eq

private def box19941_26_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram230_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram230_left : Option (Grid 12) := box19941_26_gram230_leftRows.map Grid.ofRows
private theorem box19941_26_gram230_left_eq : splitChild? row19941Orientation.signs box19941_26_gram230_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram230_left := by decide +kernel

private def box19941_26_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram230_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram230_right : Option (Grid 12) := box19941_26_gram230_rightRows.map Grid.ofRows
private theorem box19941_26_gram230_right_eq : splitChild? row19941Orientation.signs box19941_26_gram230_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram230_right := by decide +kernel

private def box19941_26_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram230_left.bind (run row19941Orientation.signs 14 0x536253b165203210b153215353b1531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_26_gram231_run0 : Option (Grid 12) := box19941_26_gram231_run0Rows.map Grid.ofRows
private theorem box19941_26_gram231_run0_eq : (box19941_26_gram230_left.bind (run row19941Orientation.signs 14 0x536253b165203210b153215353b1531050b1b031b073708187b381b3)) = box19941_26_gram231_run0 := by decide +kernel

private theorem box19941_26_gram231_run : box19941_26_gram230_left.bind (run row19941Orientation.signs 14 0x536253b165203210b153215353b1531050b1b031b073708187b381b3) = box19941_26_gram231_run0 :=
  box19941_26_gram231_run0_eq

def box19941_26_gram231 : Tree 12 := .close 14 0x536253b165203210b153215353b1531050b1b031b073708187b381b3
private theorem box19941_26_gram231_checked : box19941_26_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram231_run (by decide +kernel)

private def box19941_26_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram230_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram232_run0 : Option (Grid 12) := box19941_26_gram232_run0Rows.map Grid.ofRows
private theorem box19941_26_gram232_run0_eq : (box19941_26_gram230_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram232_run0 := by decide +kernel

private theorem box19941_26_gram232_run : box19941_26_gram230_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram232_run0 :=
  box19941_26_gram232_run0_eq

def box19941_26_gram232 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram232_checked : box19941_26_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram232_run (by decide +kernel)

def box19941_26_gram230 : Tree 12 := .split 1 0xb051 3 11 (-106910469005981) box19941_26_gram231 box19941_26_gram232
private theorem box19941_26_gram230_checked : box19941_26_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram230_run box19941_26_gram230_left_eq box19941_26_gram230_right_eq box19941_26_gram231_checked box19941_26_gram232_checked

def box19941_26_gram228 : Tree 12 := .split 1 0xa1b4 1 11 (61637225061036) box19941_26_gram229 box19941_26_gram230
private theorem box19941_26_gram228_checked : box19941_26_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram228_run box19941_26_gram228_left_eq box19941_26_gram228_right_eq box19941_26_gram229_checked box19941_26_gram230_checked

def box19941_26_gram224 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram225 box19941_26_gram228
private theorem box19941_26_gram224_checked : box19941_26_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram224_run box19941_26_gram224_left_eq box19941_26_gram224_right_eq box19941_26_gram225_checked box19941_26_gram228_checked

private def box19941_26_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram233_run0 : Option (Grid 12) := box19941_26_gram233_run0Rows.map Grid.ofRows
private theorem box19941_26_gram233_run0_eq : (box19941_26_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram233_run0 := by decide +kernel

private theorem box19941_26_gram233_run : box19941_26_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram233_run0 :=
  box19941_26_gram233_run0_eq

def box19941_26_gram233 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram233_checked : box19941_26_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram233_run (by decide +kernel)

def box19941_26_gram223 : Tree 12 := .split 1 0xb051 3 11 (-95592158019745) box19941_26_gram224 box19941_26_gram233
private theorem box19941_26_gram223_checked : box19941_26_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram213_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram223_run box19941_26_gram223_left_eq box19941_26_gram223_right_eq box19941_26_gram224_checked box19941_26_gram233_checked

def box19941_26_gram213 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram214 box19941_26_gram223
private theorem box19941_26_gram213_checked : box19941_26_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram213_run box19941_26_gram213_left_eq box19941_26_gram213_right_eq box19941_26_gram214_checked box19941_26_gram223_checked

private theorem box19941_26_gram234_run : box19941_26_gram212_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram212_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram212_right

private def box19941_26_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram212_right 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram234_left : Option (Grid 12) := box19941_26_gram234_leftRows.map Grid.ofRows
private theorem box19941_26_gram234_left_eq : splitChild? row19941Orientation.signs box19941_26_gram212_right 0 0 4 11 (95592158019744) false = box19941_26_gram234_left := by decide +kernel

private def box19941_26_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram212_right 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram234_right : Option (Grid 12) := box19941_26_gram234_rightRows.map Grid.ofRows
private theorem box19941_26_gram234_right_eq : splitChild? row19941Orientation.signs box19941_26_gram212_right 0 0 4 11 (95592158019744) true = box19941_26_gram234_right := by decide +kernel

private theorem box19941_26_gram235_run : box19941_26_gram234_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram234_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram234_left

private def box19941_26_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram234_left 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram235_left : Option (Grid 12) := box19941_26_gram235_leftRows.map Grid.ofRows
private theorem box19941_26_gram235_left_eq : splitChild? row19941Orientation.signs box19941_26_gram234_left 0 0 1 11 (50318914074800) false = box19941_26_gram235_left := by decide +kernel

private def box19941_26_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram234_left 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram235_right : Option (Grid 12) := box19941_26_gram235_rightRows.map Grid.ofRows
private theorem box19941_26_gram235_right_eq : splitChild? row19941Orientation.signs box19941_26_gram234_left 0 0 1 11 (50318914074800) true = box19941_26_gram235_right := by decide +kernel

private def box19941_26_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram235_left.bind (run row19941Orientation.signs 3 0xb031b051b231))).map Grid.toRows)
private def box19941_26_gram236_run0 : Option (Grid 12) := box19941_26_gram236_run0Rows.map Grid.ofRows
private theorem box19941_26_gram236_run0_eq : (box19941_26_gram235_left.bind (run row19941Orientation.signs 3 0xb031b051b231)) = box19941_26_gram236_run0 := by decide +kernel

private theorem box19941_26_gram236_run : box19941_26_gram235_left.bind (run row19941Orientation.signs 3 0xb031b051b231) = box19941_26_gram236_run0 :=
  box19941_26_gram236_run0_eq

private def box19941_26_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram236_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram236_left : Option (Grid 12) := box19941_26_gram236_leftRows.map Grid.ofRows
private theorem box19941_26_gram236_left_eq : splitChild? row19941Orientation.signs box19941_26_gram236_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram236_left := by decide +kernel

private def box19941_26_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram236_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram236_right : Option (Grid 12) := box19941_26_gram236_rightRows.map Grid.ofRows
private theorem box19941_26_gram236_right_eq : splitChild? row19941Orientation.signs box19941_26_gram236_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram236_right := by decide +kernel

private theorem box19941_26_gram237_run : box19941_26_gram236_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram236_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram236_left

private def box19941_26_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram236_left 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram237_left : Option (Grid 12) := box19941_26_gram237_leftRows.map Grid.ofRows
private theorem box19941_26_gram237_left_eq : splitChild? row19941Orientation.signs box19941_26_gram236_left 0 0 1 11 (39000603088564) false = box19941_26_gram237_left := by decide +kernel

private def box19941_26_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram236_left 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram237_right : Option (Grid 12) := box19941_26_gram237_rightRows.map Grid.ofRows
private theorem box19941_26_gram237_right_eq : splitChild? row19941Orientation.signs box19941_26_gram236_left 0 0 1 11 (39000603088564) true = box19941_26_gram237_right := by decide +kernel

private def box19941_26_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram237_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536232102153536221b0321021535362b0523210b2532153653221b063203210b253b052605221b0b210b05250b1b031b210))).map Grid.toRows)
private def box19941_26_gram238_run0 : Option (Grid 12) := box19941_26_gram238_run0Rows.map Grid.ofRows
private theorem box19941_26_gram238_run0_eq : (box19941_26_gram237_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536232102153536221b0321021535362b0523210b2532153653221b063203210b253b052605221b0b210b05250b1b031b210)) = box19941_26_gram238_run0 := by decide +kernel

private theorem box19941_26_gram238_run : box19941_26_gram237_left.bind (run row19941Orientation.signs 30 0x52b3b253536232102153536232102153536221b0321021535362b0523210b2532153653221b063203210b253b052605221b0b210b05250b1b031b210) = box19941_26_gram238_run0 :=
  box19941_26_gram238_run0_eq

def box19941_26_gram238 : Tree 12 := .close 30 0x52b3b253536232102153536232102153536221b0321021535362b0523210b2532153653221b063203210b253b052605221b0b210b05250b1b031b210
private theorem box19941_26_gram238_checked : box19941_26_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram237_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram238_run (by decide +kernel)

private def box19941_26_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram237_right.bind (run row19941Orientation.signs 20 0x5362653253b1534132406320321043b542b554b343b14351405143b021b0b31054b1b051b031b210))).map Grid.toRows)
private def box19941_26_gram239_run0 : Option (Grid 12) := box19941_26_gram239_run0Rows.map Grid.ofRows
private theorem box19941_26_gram239_run0_eq : (box19941_26_gram237_right.bind (run row19941Orientation.signs 20 0x5362653253b1534132406320321043b542b554b343b14351405143b021b0b31054b1b051b031b210)) = box19941_26_gram239_run0 := by decide +kernel

private theorem box19941_26_gram239_run : box19941_26_gram237_right.bind (run row19941Orientation.signs 20 0x5362653253b1534132406320321043b542b554b343b14351405143b021b0b31054b1b051b031b210) = box19941_26_gram239_run0 :=
  box19941_26_gram239_run0_eq

def box19941_26_gram239 : Tree 12 := .close 20 0x5362653253b1534132406320321043b542b554b343b14351405143b021b0b31054b1b051b031b210
private theorem box19941_26_gram239_checked : box19941_26_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram237_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram239_run (by decide +kernel)

def box19941_26_gram237 : Tree 12 := .split 0 0x0 1 11 (39000603088564) box19941_26_gram238 box19941_26_gram239
private theorem box19941_26_gram237_checked : box19941_26_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram237_run box19941_26_gram237_left_eq box19941_26_gram237_right_eq box19941_26_gram238_checked box19941_26_gram239_checked

private def box19941_26_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram236_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_26_gram240_run0 : Option (Grid 12) := box19941_26_gram240_run0Rows.map Grid.ofRows
private theorem box19941_26_gram240_run0_eq : (box19941_26_gram236_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_26_gram240_run0 := by decide +kernel

private theorem box19941_26_gram240_run : box19941_26_gram236_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_26_gram240_run0 :=
  box19941_26_gram240_run0_eq

def box19941_26_gram240 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_26_gram240_checked : box19941_26_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram236_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram240_run (by decide +kernel)

def box19941_26_gram236 : Tree 12 := .split 3 0xb031b051b231 3 11 (-95592158019745) box19941_26_gram237 box19941_26_gram240
private theorem box19941_26_gram236_checked : box19941_26_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram235_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram236_run box19941_26_gram236_left_eq box19941_26_gram236_right_eq box19941_26_gram237_checked box19941_26_gram240_checked

private def box19941_26_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram235_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram241_run0 : Option (Grid 12) := box19941_26_gram241_run0Rows.map Grid.ofRows
private theorem box19941_26_gram241_run0_eq : (box19941_26_gram235_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram241_run0 := by decide +kernel

private theorem box19941_26_gram241_run : box19941_26_gram235_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram241_run0 :=
  box19941_26_gram241_run0_eq

private def box19941_26_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram241_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram241_left : Option (Grid 12) := box19941_26_gram241_leftRows.map Grid.ofRows
private theorem box19941_26_gram241_left_eq : splitChild? row19941Orientation.signs box19941_26_gram241_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram241_left := by decide +kernel

private def box19941_26_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram241_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram241_right : Option (Grid 12) := box19941_26_gram241_rightRows.map Grid.ofRows
private theorem box19941_26_gram241_right_eq : splitChild? row19941Orientation.signs box19941_26_gram241_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram241_right := by decide +kernel

private theorem box19941_26_gram242_run : box19941_26_gram241_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram241_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram241_left

private def box19941_26_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram241_left 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram242_left : Option (Grid 12) := box19941_26_gram242_leftRows.map Grid.ofRows
private theorem box19941_26_gram242_left_eq : splitChild? row19941Orientation.signs box19941_26_gram241_left 0 0 1 11 (61637225061036) false = box19941_26_gram242_left := by decide +kernel

private def box19941_26_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram241_left 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram242_right : Option (Grid 12) := box19941_26_gram242_rightRows.map Grid.ofRows
private theorem box19941_26_gram242_right_eq : splitChild? row19941Orientation.signs box19941_26_gram241_left 0 0 1 11 (61637225061036) true = box19941_26_gram242_right := by decide +kernel

private def box19941_26_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram242_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051))).map Grid.toRows)
private def box19941_26_gram243_run0 : Option (Grid 12) := box19941_26_gram243_run0Rows.map Grid.ofRows
private theorem box19941_26_gram243_run0_eq : (box19941_26_gram242_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051)) = box19941_26_gram243_run0 := by decide +kernel

private theorem box19941_26_gram243_run : box19941_26_gram242_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051) = box19941_26_gram243_run0 :=
  box19941_26_gram243_run0_eq

def box19941_26_gram243 : Tree 12 := .close 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051
private theorem box19941_26_gram243_checked : box19941_26_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram242_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram243_run (by decide +kernel)

private def box19941_26_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram242_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051))).map Grid.toRows)
private def box19941_26_gram244_run0 : Option (Grid 12) := box19941_26_gram244_run0Rows.map Grid.ofRows
private theorem box19941_26_gram244_run0_eq : (box19941_26_gram242_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051)) = box19941_26_gram244_run0 := by decide +kernel

private theorem box19941_26_gram244_run : box19941_26_gram242_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051) = box19941_26_gram244_run0 :=
  box19941_26_gram244_run0_eq

private def box19941_26_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram244_run0 0 0 3 11 (-106910469005981) false).map Grid.toRows)
private def box19941_26_gram244_left : Option (Grid 12) := box19941_26_gram244_leftRows.map Grid.ofRows
private theorem box19941_26_gram244_left_eq : splitChild? row19941Orientation.signs box19941_26_gram244_run0 0 0 3 11 (-106910469005981) false = box19941_26_gram244_left := by decide +kernel

private def box19941_26_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram244_run0 0 0 3 11 (-106910469005981) true).map Grid.toRows)
private def box19941_26_gram244_right : Option (Grid 12) := box19941_26_gram244_rightRows.map Grid.ofRows
private theorem box19941_26_gram244_right_eq : splitChild? row19941Orientation.signs box19941_26_gram244_run0 0 0 3 11 (-106910469005981) true = box19941_26_gram244_right := by decide +kernel

private def box19941_26_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram244_left.bind (run row19941Orientation.signs 20 0xb1a7b7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731))).map Grid.toRows)
private def box19941_26_gram245_run0 : Option (Grid 12) := box19941_26_gram245_run0Rows.map Grid.ofRows
private theorem box19941_26_gram245_run0_eq : (box19941_26_gram244_left.bind (run row19941Orientation.signs 20 0xb1a7b7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731)) = box19941_26_gram245_run0 := by decide +kernel

private theorem box19941_26_gram245_run : box19941_26_gram244_left.bind (run row19941Orientation.signs 20 0xb1a7b7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731) = box19941_26_gram245_run0 :=
  box19941_26_gram245_run0_eq

def box19941_26_gram245 : Tree 12 := .close 20 0xb1a7b7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731
private theorem box19941_26_gram245_checked : box19941_26_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram244_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram245_run (by decide +kernel)

private def box19941_26_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram244_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram246_run0 : Option (Grid 12) := box19941_26_gram246_run0Rows.map Grid.ofRows
private theorem box19941_26_gram246_run0_eq : (box19941_26_gram244_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram246_run0 := by decide +kernel

private theorem box19941_26_gram246_run : box19941_26_gram244_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram246_run0 :=
  box19941_26_gram246_run0_eq

def box19941_26_gram246 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram246_checked : box19941_26_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram244_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram246_run (by decide +kernel)

def box19941_26_gram244 : Tree 12 := .split 3 0xa1b454b1b051 3 11 (-106910469005981) box19941_26_gram245 box19941_26_gram246
private theorem box19941_26_gram244_checked : box19941_26_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram242_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram244_run box19941_26_gram244_left_eq box19941_26_gram244_right_eq box19941_26_gram245_checked box19941_26_gram246_checked

def box19941_26_gram242 : Tree 12 := .split 0 0x0 1 11 (61637225061036) box19941_26_gram243 box19941_26_gram244
private theorem box19941_26_gram242_checked : box19941_26_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram242_run box19941_26_gram242_left_eq box19941_26_gram242_right_eq box19941_26_gram243_checked box19941_26_gram244_checked

private def box19941_26_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram241_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram247_run0 : Option (Grid 12) := box19941_26_gram247_run0Rows.map Grid.ofRows
private theorem box19941_26_gram247_run0_eq : (box19941_26_gram241_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram247_run0 := by decide +kernel

private theorem box19941_26_gram247_run : box19941_26_gram241_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram247_run0 :=
  box19941_26_gram247_run0_eq

def box19941_26_gram247 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram247_checked : box19941_26_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram247_run (by decide +kernel)

def box19941_26_gram241 : Tree 12 := .split 1 0xb051 3 11 (-95592158019745) box19941_26_gram242 box19941_26_gram247
private theorem box19941_26_gram241_checked : box19941_26_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram235_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram241_run box19941_26_gram241_left_eq box19941_26_gram241_right_eq box19941_26_gram242_checked box19941_26_gram247_checked

def box19941_26_gram235 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram236 box19941_26_gram241
private theorem box19941_26_gram235_checked : box19941_26_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram235_run box19941_26_gram235_left_eq box19941_26_gram235_right_eq box19941_26_gram236_checked box19941_26_gram241_checked

private theorem box19941_26_gram248_run : box19941_26_gram234_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram234_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram234_right

private def box19941_26_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram234_right 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram248_left : Option (Grid 12) := box19941_26_gram248_leftRows.map Grid.ofRows
private theorem box19941_26_gram248_left_eq : splitChild? row19941Orientation.signs box19941_26_gram234_right 0 0 1 11 (50318914074800) false = box19941_26_gram248_left := by decide +kernel

private def box19941_26_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram234_right 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram248_right : Option (Grid 12) := box19941_26_gram248_rightRows.map Grid.ofRows
private theorem box19941_26_gram248_right_eq : splitChild? row19941Orientation.signs box19941_26_gram234_right 0 0 1 11 (50318914074800) true = box19941_26_gram248_right := by decide +kernel

private def box19941_26_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram248_left.bind (run row19941Orientation.signs 7 0x43b774b1b7a1b031a1b4b052b251))).map Grid.toRows)
private def box19941_26_gram249_run0 : Option (Grid 12) := box19941_26_gram249_run0Rows.map Grid.ofRows
private theorem box19941_26_gram249_run0_eq : (box19941_26_gram248_left.bind (run row19941Orientation.signs 7 0x43b774b1b7a1b031a1b4b052b251)) = box19941_26_gram249_run0 := by decide +kernel

private theorem box19941_26_gram249_run : box19941_26_gram248_left.bind (run row19941Orientation.signs 7 0x43b774b1b7a1b031a1b4b052b251) = box19941_26_gram249_run0 :=
  box19941_26_gram249_run0_eq

private def box19941_26_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram249_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram249_left : Option (Grid 12) := box19941_26_gram249_leftRows.map Grid.ofRows
private theorem box19941_26_gram249_left_eq : splitChild? row19941Orientation.signs box19941_26_gram249_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram249_left := by decide +kernel

private def box19941_26_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram249_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram249_right : Option (Grid 12) := box19941_26_gram249_rightRows.map Grid.ofRows
private theorem box19941_26_gram249_right_eq : splitChild? row19941Orientation.signs box19941_26_gram249_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram249_right := by decide +kernel

private theorem box19941_26_gram250_run : box19941_26_gram249_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram249_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram249_left

private def box19941_26_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram249_left 0 0 4 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram250_left : Option (Grid 12) := box19941_26_gram250_leftRows.map Grid.ofRows
private theorem box19941_26_gram250_left_eq : splitChild? row19941Orientation.signs box19941_26_gram249_left 0 0 4 11 (106910469005980) false = box19941_26_gram250_left := by decide +kernel

private def box19941_26_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram249_left 0 0 4 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram250_right : Option (Grid 12) := box19941_26_gram250_rightRows.map Grid.ofRows
private theorem box19941_26_gram250_right_eq : splitChild? row19941Orientation.signs box19941_26_gram249_left 0 0 4 11 (106910469005980) true = box19941_26_gram250_right := by decide +kernel

private def box19941_26_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram250_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram251_run0 : Option (Grid 12) := box19941_26_gram251_run0Rows.map Grid.ofRows
private theorem box19941_26_gram251_run0_eq : (box19941_26_gram250_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram251_run0 := by decide +kernel

private theorem box19941_26_gram251_run : box19941_26_gram250_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram251_run0 :=
  box19941_26_gram251_run0_eq

private def box19941_26_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram251_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram251_left : Option (Grid 12) := box19941_26_gram251_leftRows.map Grid.ofRows
private theorem box19941_26_gram251_left_eq : splitChild? row19941Orientation.signs box19941_26_gram251_run0 0 0 1 11 (39000603088564) false = box19941_26_gram251_left := by decide +kernel

private def box19941_26_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram251_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram251_right : Option (Grid 12) := box19941_26_gram251_rightRows.map Grid.ofRows
private theorem box19941_26_gram251_right_eq : splitChild? row19941Orientation.signs box19941_26_gram251_run0 0 0 1 11 (39000603088564) true = box19941_26_gram251_right := by decide +kernel

private def box19941_26_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram251_left.bind (run row19941Orientation.signs 32 0x52b3b2535362321021535362321021535362321021535362653221b032405310b2534253b052504132406320b2104253b052605254b143b150b140b1b031b210))).map Grid.toRows)
private def box19941_26_gram252_run0 : Option (Grid 12) := box19941_26_gram252_run0Rows.map Grid.ofRows
private theorem box19941_26_gram252_run0_eq : (box19941_26_gram251_left.bind (run row19941Orientation.signs 32 0x52b3b2535362321021535362321021535362321021535362653221b032405310b2534253b052504132406320b2104253b052605254b143b150b140b1b031b210)) = box19941_26_gram252_run0 := by decide +kernel

private theorem box19941_26_gram252_run : box19941_26_gram251_left.bind (run row19941Orientation.signs 32 0x52b3b2535362321021535362321021535362321021535362653221b032405310b2534253b052504132406320b2104253b052605254b143b150b140b1b031b210) = box19941_26_gram252_run0 :=
  box19941_26_gram252_run0_eq

def box19941_26_gram252 : Tree 12 := .close 32 0x52b3b2535362321021535362321021535362321021535362653221b032405310b2534253b052504132406320b2104253b052605254b143b150b140b1b031b210
private theorem box19941_26_gram252_checked : box19941_26_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram251_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram252_run (by decide +kernel)

private def box19941_26_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram251_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051))).map Grid.toRows)
private def box19941_26_gram253_run0 : Option (Grid 12) := box19941_26_gram253_run0Rows.map Grid.ofRows
private theorem box19941_26_gram253_run0_eq : (box19941_26_gram251_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051)) = box19941_26_gram253_run0 := by decide +kernel

private theorem box19941_26_gram253_run : box19941_26_gram251_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051) = box19941_26_gram253_run0 :=
  box19941_26_gram253_run0_eq

def box19941_26_gram253 : Tree 12 := .close 6 0x73b0b730b31070b1b7a1b051
private theorem box19941_26_gram253_checked : box19941_26_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram253_run (by decide +kernel)

def box19941_26_gram251 : Tree 12 := .split 1 0xa1b4 1 11 (39000603088564) box19941_26_gram252 box19941_26_gram253
private theorem box19941_26_gram251_checked : box19941_26_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram250_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram251_run box19941_26_gram251_left_eq box19941_26_gram251_right_eq box19941_26_gram252_checked box19941_26_gram253_checked

private def box19941_26_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram250_right.bind (run row19941Orientation.signs 13 0xb073b05270b1b7a16320b21071b36052b7a1a1b450b454b140b1))).map Grid.toRows)
private def box19941_26_gram254_run0 : Option (Grid 12) := box19941_26_gram254_run0Rows.map Grid.ofRows
private theorem box19941_26_gram254_run0_eq : (box19941_26_gram250_right.bind (run row19941Orientation.signs 13 0xb073b05270b1b7a16320b21071b36052b7a1a1b450b454b140b1)) = box19941_26_gram254_run0 := by decide +kernel

private theorem box19941_26_gram254_run : box19941_26_gram250_right.bind (run row19941Orientation.signs 13 0xb073b05270b1b7a16320b21071b36052b7a1a1b450b454b140b1) = box19941_26_gram254_run0 :=
  box19941_26_gram254_run0_eq

private def box19941_26_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram254_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram254_left : Option (Grid 12) := box19941_26_gram254_leftRows.map Grid.ofRows
private theorem box19941_26_gram254_left_eq : splitChild? row19941Orientation.signs box19941_26_gram254_run0 0 0 1 11 (39000603088564) false = box19941_26_gram254_left := by decide +kernel

private def box19941_26_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram254_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram254_right : Option (Grid 12) := box19941_26_gram254_rightRows.map Grid.ofRows
private theorem box19941_26_gram254_right_eq : splitChild? row19941Orientation.signs box19941_26_gram254_run0 0 0 1 11 (39000603088564) true = box19941_26_gram254_right := by decide +kernel

private def box19941_26_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram254_left.bind (run row19941Orientation.signs 19 0x536253415431321043b521535362653221b03240b21042b553b4b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_26_gram255_run0 : Option (Grid 12) := box19941_26_gram255_run0Rows.map Grid.ofRows
private theorem box19941_26_gram255_run0_eq : (box19941_26_gram254_left.bind (run row19941Orientation.signs 19 0x536253415431321043b521535362653221b03240b21042b553b4b05254b143b140b1b031b210)) = box19941_26_gram255_run0 := by decide +kernel

private theorem box19941_26_gram255_run : box19941_26_gram254_left.bind (run row19941Orientation.signs 19 0x536253415431321043b521535362653221b03240b21042b553b4b05254b143b140b1b031b210) = box19941_26_gram255_run0 :=
  box19941_26_gram255_run0_eq

def box19941_26_gram255 : Tree 12 := .close 19 0x536253415431321043b521535362653221b03240b21042b553b4b05254b143b140b1b031b210
private theorem box19941_26_gram255_checked : box19941_26_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram254_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram255_run (by decide +kernel)

private def box19941_26_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram254_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_26_gram256_run0 : Option (Grid 12) := box19941_26_gram256_run0Rows.map Grid.ofRows
private theorem box19941_26_gram256_run0_eq : (box19941_26_gram254_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_26_gram256_run0 := by decide +kernel

private theorem box19941_26_gram256_run : box19941_26_gram254_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_26_gram256_run0 :=
  box19941_26_gram256_run0_eq

def box19941_26_gram256 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_26_gram256_checked : box19941_26_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram254_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram256_run (by decide +kernel)

def box19941_26_gram254 : Tree 12 := .split 13 0xb073b05270b1b7a16320b21071b36052b7a1a1b450b454b140b1 1 11 (39000603088564) box19941_26_gram255 box19941_26_gram256
private theorem box19941_26_gram254_checked : box19941_26_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram250_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram254_run box19941_26_gram254_left_eq box19941_26_gram254_right_eq box19941_26_gram255_checked box19941_26_gram256_checked

def box19941_26_gram250 : Tree 12 := .split 0 0x0 4 11 (106910469005980) box19941_26_gram251 box19941_26_gram254
private theorem box19941_26_gram250_checked : box19941_26_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram250_run box19941_26_gram250_left_eq box19941_26_gram250_right_eq box19941_26_gram251_checked box19941_26_gram254_checked

private def box19941_26_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram249_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_26_gram257_run0 : Option (Grid 12) := box19941_26_gram257_run0Rows.map Grid.ofRows
private theorem box19941_26_gram257_run0_eq : (box19941_26_gram249_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_26_gram257_run0 := by decide +kernel

private theorem box19941_26_gram257_run : box19941_26_gram249_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_26_gram257_run0 :=
  box19941_26_gram257_run0_eq

def box19941_26_gram257 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_26_gram257_checked : box19941_26_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram257_run (by decide +kernel)

def box19941_26_gram249 : Tree 12 := .split 7 0x43b774b1b7a1b031a1b4b052b251 3 11 (-95592158019745) box19941_26_gram250 box19941_26_gram257
private theorem box19941_26_gram249_checked : box19941_26_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram249_run box19941_26_gram249_left_eq box19941_26_gram249_right_eq box19941_26_gram250_checked box19941_26_gram257_checked

private def box19941_26_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram248_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram258_run0 : Option (Grid 12) := box19941_26_gram258_run0Rows.map Grid.ofRows
private theorem box19941_26_gram258_run0_eq : (box19941_26_gram248_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram258_run0 := by decide +kernel

private theorem box19941_26_gram258_run : box19941_26_gram248_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram258_run0 :=
  box19941_26_gram258_run0_eq

private def box19941_26_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram258_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram258_left : Option (Grid 12) := box19941_26_gram258_leftRows.map Grid.ofRows
private theorem box19941_26_gram258_left_eq : splitChild? row19941Orientation.signs box19941_26_gram258_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram258_left := by decide +kernel

private def box19941_26_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram258_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram258_right : Option (Grid 12) := box19941_26_gram258_rightRows.map Grid.ofRows
private theorem box19941_26_gram258_right_eq : splitChild? row19941Orientation.signs box19941_26_gram258_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram258_right := by decide +kernel

private theorem box19941_26_gram259_run : box19941_26_gram258_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram258_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram258_left

private def box19941_26_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram258_left 0 0 4 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram259_left : Option (Grid 12) := box19941_26_gram259_leftRows.map Grid.ofRows
private theorem box19941_26_gram259_left_eq : splitChild? row19941Orientation.signs box19941_26_gram258_left 0 0 4 11 (106910469005980) false = box19941_26_gram259_left := by decide +kernel

private def box19941_26_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram258_left 0 0 4 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram259_right : Option (Grid 12) := box19941_26_gram259_rightRows.map Grid.ofRows
private theorem box19941_26_gram259_right_eq : splitChild? row19941Orientation.signs box19941_26_gram258_left 0 0 4 11 (106910469005980) true = box19941_26_gram259_right := by decide +kernel

private def box19941_26_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram259_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram260_run0 : Option (Grid 12) := box19941_26_gram260_run0Rows.map Grid.ofRows
private theorem box19941_26_gram260_run0_eq : (box19941_26_gram259_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram260_run0 := by decide +kernel

private theorem box19941_26_gram260_run : box19941_26_gram259_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram260_run0 :=
  box19941_26_gram260_run0_eq

private def box19941_26_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram260_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram260_left : Option (Grid 12) := box19941_26_gram260_leftRows.map Grid.ofRows
private theorem box19941_26_gram260_left_eq : splitChild? row19941Orientation.signs box19941_26_gram260_run0 0 0 1 11 (61637225061036) false = box19941_26_gram260_left := by decide +kernel

private def box19941_26_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram260_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram260_right : Option (Grid 12) := box19941_26_gram260_rightRows.map Grid.ofRows
private theorem box19941_26_gram260_right_eq : splitChild? row19941Orientation.signs box19941_26_gram260_run0 0 0 1 11 (61637225061036) true = box19941_26_gram260_right := by decide +kernel

private def box19941_26_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram260_left.bind (run row19941Orientation.signs 7 0x10b550b4b07354b170b1b7a1b731))).map Grid.toRows)
private def box19941_26_gram261_run0 : Option (Grid 12) := box19941_26_gram261_run0Rows.map Grid.ofRows
private theorem box19941_26_gram261_run0_eq : (box19941_26_gram260_left.bind (run row19941Orientation.signs 7 0x10b550b4b07354b170b1b7a1b731)) = box19941_26_gram261_run0 := by decide +kernel

private theorem box19941_26_gram261_run : box19941_26_gram260_left.bind (run row19941Orientation.signs 7 0x10b550b4b07354b170b1b7a1b731) = box19941_26_gram261_run0 :=
  box19941_26_gram261_run0_eq

def box19941_26_gram261 : Tree 12 := .close 7 0x10b550b4b07354b170b1b7a1b731
private theorem box19941_26_gram261_checked : box19941_26_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram260_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram261_run (by decide +kernel)

private def box19941_26_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram260_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b051b731))).map Grid.toRows)
private def box19941_26_gram262_run0 : Option (Grid 12) := box19941_26_gram262_run0Rows.map Grid.ofRows
private theorem box19941_26_gram262_run0_eq : (box19941_26_gram260_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b051b731)) = box19941_26_gram262_run0 := by decide +kernel

private theorem box19941_26_gram262_run : box19941_26_gram260_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b051b731) = box19941_26_gram262_run0 :=
  box19941_26_gram262_run0_eq

def box19941_26_gram262 : Tree 12 := .close 7 0xb07370b1b7a171baa1b4b051b731
private theorem box19941_26_gram262_checked : box19941_26_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram262_run (by decide +kernel)

def box19941_26_gram260 : Tree 12 := .split 1 0xa1b4 1 11 (61637225061036) box19941_26_gram261 box19941_26_gram262
private theorem box19941_26_gram260_checked : box19941_26_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram260_run box19941_26_gram260_left_eq box19941_26_gram260_right_eq box19941_26_gram261_checked box19941_26_gram262_checked

private def box19941_26_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram259_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram263_run0 : Option (Grid 12) := box19941_26_gram263_run0Rows.map Grid.ofRows
private theorem box19941_26_gram263_run0_eq : (box19941_26_gram259_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram263_run0 := by decide +kernel

private theorem box19941_26_gram263_run : box19941_26_gram259_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram263_run0 :=
  box19941_26_gram263_run0_eq

private def box19941_26_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram263_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram263_left : Option (Grid 12) := box19941_26_gram263_leftRows.map Grid.ofRows
private theorem box19941_26_gram263_left_eq : splitChild? row19941Orientation.signs box19941_26_gram263_run0 0 0 1 11 (61637225061036) false = box19941_26_gram263_left := by decide +kernel

private def box19941_26_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram263_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram263_right : Option (Grid 12) := box19941_26_gram263_rightRows.map Grid.ofRows
private theorem box19941_26_gram263_right_eq : splitChild? row19941Orientation.signs box19941_26_gram263_run0 0 0 1 11 (61637225061036) true = box19941_26_gram263_right := by decide +kernel

private def box19941_26_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram263_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051))).map Grid.toRows)
private def box19941_26_gram264_run0 : Option (Grid 12) := box19941_26_gram264_run0Rows.map Grid.ofRows
private theorem box19941_26_gram264_run0_eq : (box19941_26_gram263_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051)) = box19941_26_gram264_run0 := by decide +kernel

private theorem box19941_26_gram264_run : box19941_26_gram263_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051) = box19941_26_gram264_run0 :=
  box19941_26_gram264_run0_eq

def box19941_26_gram264 : Tree 12 := .close 4 0x70b370b1b7a1b051
private theorem box19941_26_gram264_checked : box19941_26_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram264_run (by decide +kernel)

private def box19941_26_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram263_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_26_gram265_run0 : Option (Grid 12) := box19941_26_gram265_run0Rows.map Grid.ofRows
private theorem box19941_26_gram265_run0_eq : (box19941_26_gram263_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731)) = box19941_26_gram265_run0 := by decide +kernel

private theorem box19941_26_gram265_run : box19941_26_gram263_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731) = box19941_26_gram265_run0 :=
  box19941_26_gram265_run0_eq

def box19941_26_gram265 : Tree 12 := .close 5 0xb7a1b74174ba71bab731
private theorem box19941_26_gram265_checked : box19941_26_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram265_run (by decide +kernel)

def box19941_26_gram263 : Tree 12 := .split 1 0xa1b4 1 11 (61637225061036) box19941_26_gram264 box19941_26_gram265
private theorem box19941_26_gram263_checked : box19941_26_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram259_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram263_run box19941_26_gram263_left_eq box19941_26_gram263_right_eq box19941_26_gram264_checked box19941_26_gram265_checked

def box19941_26_gram259 : Tree 12 := .split 0 0x0 4 11 (106910469005980) box19941_26_gram260 box19941_26_gram263
private theorem box19941_26_gram259_checked : box19941_26_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram259_run box19941_26_gram259_left_eq box19941_26_gram259_right_eq box19941_26_gram260_checked box19941_26_gram263_checked

private def box19941_26_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram258_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram266_run0 : Option (Grid 12) := box19941_26_gram266_run0Rows.map Grid.ofRows
private theorem box19941_26_gram266_run0_eq : (box19941_26_gram258_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram266_run0 := by decide +kernel

private theorem box19941_26_gram266_run : box19941_26_gram258_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram266_run0 :=
  box19941_26_gram266_run0_eq

def box19941_26_gram266 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram266_checked : box19941_26_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram266_run (by decide +kernel)

def box19941_26_gram258 : Tree 12 := .split 1 0xb051 3 11 (-95592158019745) box19941_26_gram259 box19941_26_gram266
private theorem box19941_26_gram258_checked : box19941_26_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram248_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram258_run box19941_26_gram258_left_eq box19941_26_gram258_right_eq box19941_26_gram259_checked box19941_26_gram266_checked

def box19941_26_gram248 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram249 box19941_26_gram258
private theorem box19941_26_gram248_checked : box19941_26_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram248_run box19941_26_gram248_left_eq box19941_26_gram248_right_eq box19941_26_gram249_checked box19941_26_gram258_checked

def box19941_26_gram234 : Tree 12 := .split 0 0x0 4 11 (95592158019744) box19941_26_gram235 box19941_26_gram248
private theorem box19941_26_gram234_checked : box19941_26_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram212_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram234_run box19941_26_gram234_left_eq box19941_26_gram234_right_eq box19941_26_gram235_checked box19941_26_gram248_checked

def box19941_26_gram212 : Tree 12 := .split 0 0x0 4 11 (72955536047272) box19941_26_gram213 box19941_26_gram234
private theorem box19941_26_gram212_checked : box19941_26_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram212_run box19941_26_gram212_left_eq box19941_26_gram212_right_eq box19941_26_gram213_checked box19941_26_gram234_checked

private def box19941_26_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram211_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_26_gram267_run0 : Option (Grid 12) := box19941_26_gram267_run0Rows.map Grid.ofRows
private theorem box19941_26_gram267_run0_eq : (box19941_26_gram211_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_26_gram267_run0 := by decide +kernel

private theorem box19941_26_gram267_run : box19941_26_gram211_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_26_gram267_run0 :=
  box19941_26_gram267_run0_eq

def box19941_26_gram267 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_26_gram267_checked : box19941_26_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram267_run (by decide +kernel)

def box19941_26_gram211 : Tree 12 := .split 0 0x0 3 11 (-72955536047273) box19941_26_gram212 box19941_26_gram267
theorem box19941_26_gram211_checked : box19941_26_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram211_run box19941_26_gram211_left_eq box19941_26_gram211_right_eq box19941_26_gram212_checked box19941_26_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
