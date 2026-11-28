module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram977_run : box27686_26_gram976_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram976_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram976_left

private def box27686_26_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram976_left 0 0 3 7 (43690605535665) false).map Grid.toRows)
private def box27686_26_gram977_left : Option (Grid 12) := box27686_26_gram977_leftRows.map Grid.ofRows
private theorem box27686_26_gram977_left_eq : splitChild? row27686Orientation.signs box27686_26_gram976_left 0 0 3 7 (43690605535665) false = box27686_26_gram977_left := by decide +kernel

private def box27686_26_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram976_left 0 0 3 7 (43690605535665) true).map Grid.toRows)
private def box27686_26_gram977_right : Option (Grid 12) := box27686_26_gram977_rightRows.map Grid.ofRows
private theorem box27686_26_gram977_right_eq : splitChild? row27686Orientation.signs box27686_26_gram976_left 0 0 3 7 (43690605535665) true = box27686_26_gram977_right := by decide +kernel

private theorem box27686_26_gram978_run : box27686_26_gram977_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram977_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram977_left

private def box27686_26_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram977_left 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram978_left : Option (Grid 12) := box27686_26_gram978_leftRows.map Grid.ofRows
private theorem box27686_26_gram978_left_eq : splitChild? row27686Orientation.signs box27686_26_gram977_left 0 0 1 10 (50318914074800) false = box27686_26_gram978_left := by decide +kernel

private def box27686_26_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram977_left 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram978_right : Option (Grid 12) := box27686_26_gram978_rightRows.map Grid.ofRows
private theorem box27686_26_gram978_right_eq : splitChild? row27686Orientation.signs box27686_26_gram977_left 0 0 1 10 (50318914074800) true = box27686_26_gram978_right := by decide +kernel

private theorem box27686_26_gram979_run : box27686_26_gram978_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram978_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram978_left

private def box27686_26_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram978_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram979_left : Option (Grid 12) := box27686_26_gram979_leftRows.map Grid.ofRows
private theorem box27686_26_gram979_left_eq : splitChild? row27686Orientation.signs box27686_26_gram978_left 0 0 1 7 (-95266550921493) false = box27686_26_gram979_left := by decide +kernel

private def box27686_26_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram978_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram979_right : Option (Grid 12) := box27686_26_gram979_rightRows.map Grid.ofRows
private theorem box27686_26_gram979_right_eq : splitChild? row27686Orientation.signs box27686_26_gram978_left 0 0 1 7 (-95266550921493) true = box27686_26_gram979_right := by decide +kernel

private def box27686_26_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram979_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_26_gram980_run0 : Option (Grid 12) := box27686_26_gram980_run0Rows.map Grid.ofRows
private theorem box27686_26_gram980_run0_eq : (box27686_26_gram979_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_26_gram980_run0 := by decide +kernel

private theorem box27686_26_gram980_run : box27686_26_gram979_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_26_gram980_run0 :=
  box27686_26_gram980_run0_eq

private def box27686_26_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram980_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram980_left : Option (Grid 12) := box27686_26_gram980_leftRows.map Grid.ofRows
private theorem box27686_26_gram980_left_eq : splitChild? row27686Orientation.signs box27686_26_gram980_run0 0 0 3 7 (31898843939491) false = box27686_26_gram980_left := by decide +kernel

private def box27686_26_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram980_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram980_right : Option (Grid 12) := box27686_26_gram980_rightRows.map Grid.ofRows
private theorem box27686_26_gram980_right_eq : splitChild? row27686Orientation.signs box27686_26_gram980_run0 0 0 3 7 (31898843939491) true = box27686_26_gram980_right := by decide +kernel

private def box27686_26_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram980_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram981_run0 : Option (Grid 12) := box27686_26_gram981_run0Rows.map Grid.ofRows
private theorem box27686_26_gram981_run0_eq : (box27686_26_gram980_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_26_gram981_run0 := by decide +kernel

private theorem box27686_26_gram981_run : box27686_26_gram980_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_26_gram981_run0 :=
  box27686_26_gram981_run0_eq

def box27686_26_gram981 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_26_gram981_checked : box27686_26_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram980_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram981_run (by decide +kernel)

private def box27686_26_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram980_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_26_gram982_run0 : Option (Grid 12) := box27686_26_gram982_run0Rows.map Grid.ofRows
private theorem box27686_26_gram982_run0_eq : (box27686_26_gram980_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_26_gram982_run0 := by decide +kernel

private theorem box27686_26_gram982_run : box27686_26_gram980_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_26_gram982_run0 :=
  box27686_26_gram982_run0_eq

private def box27686_26_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram982_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram982_left : Option (Grid 12) := box27686_26_gram982_leftRows.map Grid.ofRows
private theorem box27686_26_gram982_left_eq : splitChild? row27686Orientation.signs box27686_26_gram982_run0 0 0 1 10 (39000603088564) false = box27686_26_gram982_left := by decide +kernel

private def box27686_26_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram982_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram982_right : Option (Grid 12) := box27686_26_gram982_rightRows.map Grid.ofRows
private theorem box27686_26_gram982_right_eq : splitChild? row27686Orientation.signs box27686_26_gram982_run0 0 0 1 10 (39000603088564) true = box27686_26_gram982_right := by decide +kernel

private def box27686_26_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram982_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_26_gram983_run0 : Option (Grid 12) := box27686_26_gram983_run0Rows.map Grid.ofRows
private theorem box27686_26_gram983_run0_eq : (box27686_26_gram982_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_26_gram983_run0 := by decide +kernel

private theorem box27686_26_gram983_run : box27686_26_gram982_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_26_gram983_run0 :=
  box27686_26_gram983_run0_eq

def box27686_26_gram983 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_26_gram983_checked : box27686_26_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram983_run (by decide +kernel)

private def box27686_26_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram982_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram984_run0 : Option (Grid 12) := box27686_26_gram984_run0Rows.map Grid.ofRows
private theorem box27686_26_gram984_run0_eq : (box27686_26_gram982_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371)) = box27686_26_gram984_run0 := by decide +kernel

private theorem box27686_26_gram984_run : box27686_26_gram982_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371) = box27686_26_gram984_run0 :=
  box27686_26_gram984_run0_eq

def box27686_26_gram984 : Tree 12 := .close 8 0x87418490984084a7807387a187a3a371
private theorem box27686_26_gram984_checked : box27686_26_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram984_run (by decide +kernel)

def box27686_26_gram982 : Tree 12 := .split 3 0x87a3a3717031 1 10 (39000603088564) box27686_26_gram983 box27686_26_gram984
private theorem box27686_26_gram982_checked : box27686_26_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram982_run box27686_26_gram982_left_eq box27686_26_gram982_right_eq box27686_26_gram983_checked box27686_26_gram984_checked

def box27686_26_gram980 : Tree 12 := .split 2 0xa4718471 3 7 (31898843939491) box27686_26_gram981 box27686_26_gram982
private theorem box27686_26_gram980_checked : box27686_26_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram979_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram980_run box27686_26_gram980_left_eq box27686_26_gram980_right_eq box27686_26_gram981_checked box27686_26_gram982_checked

private def box27686_26_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram979_right.bind (run row27686Orientation.signs 12 0x9174978387a19180984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_26_gram985_run0 : Option (Grid 12) := box27686_26_gram985_run0Rows.map Grid.ofRows
private theorem box27686_26_gram985_run0_eq : (box27686_26_gram979_right.bind (run row27686Orientation.signs 12 0x9174978387a19180984084a78173807387a1a47184717031)) = box27686_26_gram985_run0 := by decide +kernel

private theorem box27686_26_gram985_run : box27686_26_gram979_right.bind (run row27686Orientation.signs 12 0x9174978387a19180984084a78173807387a1a47184717031) = box27686_26_gram985_run0 :=
  box27686_26_gram985_run0_eq

def box27686_26_gram985 : Tree 12 := .close 12 0x9174978387a19180984084a78173807387a1a47184717031
private theorem box27686_26_gram985_checked : box27686_26_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram985_run (by decide +kernel)

def box27686_26_gram979 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram980 box27686_26_gram985
private theorem box27686_26_gram979_checked : box27686_26_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram979_run box27686_26_gram979_left_eq box27686_26_gram979_right_eq box27686_26_gram980_checked box27686_26_gram985_checked

private theorem box27686_26_gram986_run : box27686_26_gram978_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram978_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram978_right

private def box27686_26_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram978_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram986_left : Option (Grid 12) := box27686_26_gram986_leftRows.map Grid.ofRows
private theorem box27686_26_gram986_left_eq : splitChild? row27686Orientation.signs box27686_26_gram978_right 0 0 1 7 (-95266550921493) false = box27686_26_gram986_left := by decide +kernel

private def box27686_26_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram978_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram986_right : Option (Grid 12) := box27686_26_gram986_rightRows.map Grid.ofRows
private theorem box27686_26_gram986_right_eq : splitChild? row27686Orientation.signs box27686_26_gram978_right 0 0 1 7 (-95266550921493) true = box27686_26_gram986_right := by decide +kernel

private def box27686_26_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram986_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_26_gram987_run0 : Option (Grid 12) := box27686_26_gram987_run0Rows.map Grid.ofRows
private theorem box27686_26_gram987_run0_eq : (box27686_26_gram986_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_26_gram987_run0 := by decide +kernel

private theorem box27686_26_gram987_run : box27686_26_gram986_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_26_gram987_run0 :=
  box27686_26_gram987_run0_eq

private def box27686_26_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram987_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram987_left : Option (Grid 12) := box27686_26_gram987_leftRows.map Grid.ofRows
private theorem box27686_26_gram987_left_eq : splitChild? row27686Orientation.signs box27686_26_gram987_run0 0 0 3 7 (31898843939491) false = box27686_26_gram987_left := by decide +kernel

private def box27686_26_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram987_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram987_right : Option (Grid 12) := box27686_26_gram987_rightRows.map Grid.ofRows
private theorem box27686_26_gram987_right_eq : splitChild? row27686Orientation.signs box27686_26_gram987_run0 0 0 3 7 (31898843939491) true = box27686_26_gram987_right := by decide +kernel

private def box27686_26_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram987_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram988_run0 : Option (Grid 12) := box27686_26_gram988_run0Rows.map Grid.ofRows
private theorem box27686_26_gram988_run0_eq : (box27686_26_gram987_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_26_gram988_run0 := by decide +kernel

private theorem box27686_26_gram988_run : box27686_26_gram987_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_26_gram988_run0 :=
  box27686_26_gram988_run0_eq

def box27686_26_gram988 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_26_gram988_checked : box27686_26_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram987_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram988_run (by decide +kernel)

private def box27686_26_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram987_right.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram989_run0 : Option (Grid 12) := box27686_26_gram989_run0Rows.map Grid.ofRows
private theorem box27686_26_gram989_run0_eq : (box27686_26_gram987_right.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031)) = box27686_26_gram989_run0 := by decide +kernel

private theorem box27686_26_gram989_run : box27686_26_gram987_right.bind (run row27686Orientation.signs 11 0x9074978340818490984084a7807387a187a3a3717031) = box27686_26_gram989_run0 :=
  box27686_26_gram989_run0_eq

def box27686_26_gram989 : Tree 12 := .close 11 0x9074978340818490984084a7807387a187a3a3717031
private theorem box27686_26_gram989_checked : box27686_26_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram987_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram989_run (by decide +kernel)

def box27686_26_gram987 : Tree 12 := .split 2 0xa4718471 3 7 (31898843939491) box27686_26_gram988 box27686_26_gram989
private theorem box27686_26_gram987_checked : box27686_26_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram986_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram987_run box27686_26_gram987_left_eq box27686_26_gram987_right_eq box27686_26_gram988_checked box27686_26_gram989_checked

private def box27686_26_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram986_right.bind (run row27686Orientation.signs 19 0x978197318190981071949174978387a19180984084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_26_gram990_run0 : Option (Grid 12) := box27686_26_gram990_run0Rows.map Grid.ofRows
private theorem box27686_26_gram990_run0_eq : (box27686_26_gram986_right.bind (run row27686Orientation.signs 19 0x978197318190981071949174978387a19180984084a78173807387a187a3a4718471a3717031)) = box27686_26_gram990_run0 := by decide +kernel

private theorem box27686_26_gram990_run : box27686_26_gram986_right.bind (run row27686Orientation.signs 19 0x978197318190981071949174978387a19180984084a78173807387a187a3a4718471a3717031) = box27686_26_gram990_run0 :=
  box27686_26_gram990_run0_eq

def box27686_26_gram990 : Tree 12 := .close 19 0x978197318190981071949174978387a19180984084a78173807387a187a3a4718471a3717031
private theorem box27686_26_gram990_checked : box27686_26_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram990_run (by decide +kernel)

def box27686_26_gram986 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram987 box27686_26_gram990
private theorem box27686_26_gram986_checked : box27686_26_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram986_run box27686_26_gram986_left_eq box27686_26_gram986_right_eq box27686_26_gram987_checked box27686_26_gram990_checked

def box27686_26_gram978 : Tree 12 := .split 0 0x0 1 10 (50318914074800) box27686_26_gram979 box27686_26_gram986
private theorem box27686_26_gram978_checked : box27686_26_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram977_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram978_run box27686_26_gram978_left_eq box27686_26_gram978_right_eq box27686_26_gram979_checked box27686_26_gram986_checked

private theorem box27686_26_gram991_run : box27686_26_gram977_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram977_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram977_right

private def box27686_26_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram977_right 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram991_left : Option (Grid 12) := box27686_26_gram991_leftRows.map Grid.ofRows
private theorem box27686_26_gram991_left_eq : splitChild? row27686Orientation.signs box27686_26_gram977_right 0 0 1 10 (50318914074800) false = box27686_26_gram991_left := by decide +kernel

private def box27686_26_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram977_right 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram991_right : Option (Grid 12) := box27686_26_gram991_rightRows.map Grid.ofRows
private theorem box27686_26_gram991_right_eq : splitChild? row27686Orientation.signs box27686_26_gram977_right 0 0 1 10 (50318914074800) true = box27686_26_gram991_right := by decide +kernel

private theorem box27686_26_gram992_run : box27686_26_gram991_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram991_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram991_left

private def box27686_26_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram991_left 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram992_left : Option (Grid 12) := box27686_26_gram992_leftRows.map Grid.ofRows
private theorem box27686_26_gram992_left_eq : splitChild? row27686Orientation.signs box27686_26_gram991_left 0 0 1 7 (-95266550921493) false = box27686_26_gram992_left := by decide +kernel

private def box27686_26_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram991_left 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram992_right : Option (Grid 12) := box27686_26_gram992_rightRows.map Grid.ofRows
private theorem box27686_26_gram992_right_eq : splitChild? row27686Orientation.signs box27686_26_gram991_left 0 0 1 7 (-95266550921493) true = box27686_26_gram992_right := by decide +kernel

private def box27686_26_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram992_left.bind (run row27686Orientation.signs 7 0x3210a25121303210213084713271))).map Grid.toRows)
private def box27686_26_gram993_run0 : Option (Grid 12) := box27686_26_gram993_run0Rows.map Grid.ofRows
private theorem box27686_26_gram993_run0_eq : (box27686_26_gram992_left.bind (run row27686Orientation.signs 7 0x3210a25121303210213084713271)) = box27686_26_gram993_run0 := by decide +kernel

private theorem box27686_26_gram993_run : box27686_26_gram992_left.bind (run row27686Orientation.signs 7 0x3210a25121303210213084713271) = box27686_26_gram993_run0 :=
  box27686_26_gram993_run0_eq

private def box27686_26_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram993_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram993_left : Option (Grid 12) := box27686_26_gram993_leftRows.map Grid.ofRows
private theorem box27686_26_gram993_left_eq : splitChild? row27686Orientation.signs box27686_26_gram993_run0 0 0 3 7 (55482367131839) false = box27686_26_gram993_left := by decide +kernel

private def box27686_26_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram993_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram993_right : Option (Grid 12) := box27686_26_gram993_rightRows.map Grid.ofRows
private theorem box27686_26_gram993_right_eq : splitChild? row27686Orientation.signs box27686_26_gram993_run0 0 0 3 7 (55482367131839) true = box27686_26_gram993_right := by decide +kernel

private def box27686_26_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram993_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram994_run0 : Option (Grid 12) := box27686_26_gram994_run0Rows.map Grid.ofRows
private theorem box27686_26_gram994_run0_eq : (box27686_26_gram993_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram994_run0 := by decide +kernel

private theorem box27686_26_gram994_run : box27686_26_gram993_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram994_run0 :=
  box27686_26_gram994_run0_eq

private def box27686_26_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram994_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram994_left : Option (Grid 12) := box27686_26_gram994_leftRows.map Grid.ofRows
private theorem box27686_26_gram994_left_eq : splitChild? row27686Orientation.signs box27686_26_gram994_run0 0 0 1 10 (39000603088564) false = box27686_26_gram994_left := by decide +kernel

private def box27686_26_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram994_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram994_right : Option (Grid 12) := box27686_26_gram994_rightRows.map Grid.ofRows
private theorem box27686_26_gram994_right_eq : splitChild? row27686Orientation.signs box27686_26_gram994_run0 0 0 1 10 (39000603088564) true = box27686_26_gram994_right := by decide +kernel

private def box27686_26_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram994_left.bind (run row27686Orientation.signs 9 0x8490984084a7807387a187a585a175a1a471))).map Grid.toRows)
private def box27686_26_gram995_run0 : Option (Grid 12) := box27686_26_gram995_run0Rows.map Grid.ofRows
private theorem box27686_26_gram995_run0_eq : (box27686_26_gram994_left.bind (run row27686Orientation.signs 9 0x8490984084a7807387a187a585a175a1a471)) = box27686_26_gram995_run0 := by decide +kernel

private theorem box27686_26_gram995_run : box27686_26_gram994_left.bind (run row27686Orientation.signs 9 0x8490984084a7807387a187a585a175a1a471) = box27686_26_gram995_run0 :=
  box27686_26_gram995_run0_eq

def box27686_26_gram995 : Tree 12 := .close 9 0x8490984084a7807387a187a585a175a1a471
private theorem box27686_26_gram995_checked : box27686_26_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram995_run (by decide +kernel)

private def box27686_26_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram994_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_26_gram996_run0 : Option (Grid 12) := box27686_26_gram996_run0Rows.map Grid.ofRows
private theorem box27686_26_gram996_run0_eq : (box27686_26_gram994_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_26_gram996_run0 := by decide +kernel

private theorem box27686_26_gram996_run : box27686_26_gram994_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_26_gram996_run0 :=
  box27686_26_gram996_run0_eq

def box27686_26_gram996 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_26_gram996_checked : box27686_26_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram996_run (by decide +kernel)

def box27686_26_gram994 : Tree 12 := .split 1 0x7031 1 10 (39000603088564) box27686_26_gram995 box27686_26_gram996
private theorem box27686_26_gram994_checked : box27686_26_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram994_run box27686_26_gram994_left_eq box27686_26_gram994_right_eq box27686_26_gram995_checked box27686_26_gram996_checked

private def box27686_26_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram993_right.bind (run row27686Orientation.signs 19 0x321092312130321082732130321021303210a321923082302130321091732173437132717031))).map Grid.toRows)
private def box27686_26_gram997_run0 : Option (Grid 12) := box27686_26_gram997_run0Rows.map Grid.ofRows
private theorem box27686_26_gram997_run0_eq : (box27686_26_gram993_right.bind (run row27686Orientation.signs 19 0x321092312130321082732130321021303210a321923082302130321091732173437132717031)) = box27686_26_gram997_run0 := by decide +kernel

private theorem box27686_26_gram997_run : box27686_26_gram993_right.bind (run row27686Orientation.signs 19 0x321092312130321082732130321021303210a321923082302130321091732173437132717031) = box27686_26_gram997_run0 :=
  box27686_26_gram997_run0_eq

private def box27686_26_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram997_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram997_left : Option (Grid 12) := box27686_26_gram997_leftRows.map Grid.ofRows
private theorem box27686_26_gram997_left_eq : splitChild? row27686Orientation.signs box27686_26_gram997_run0 0 0 1 10 (39000603088564) false = box27686_26_gram997_left := by decide +kernel

private def box27686_26_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram997_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram997_right : Option (Grid 12) := box27686_26_gram997_rightRows.map Grid.ofRows
private theorem box27686_26_gram997_right_eq : splitChild? row27686Orientation.signs box27686_26_gram997_run0 0 0 1 10 (39000603088564) true = box27686_26_gram997_right := by decide +kernel

private def box27686_26_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram997_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251))).map Grid.toRows)
private def box27686_26_gram998_run0 : Option (Grid 12) := box27686_26_gram998_run0Rows.map Grid.ofRows
private theorem box27686_26_gram998_run0_eq : (box27686_26_gram997_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251)) = box27686_26_gram998_run0 := by decide +kernel

private theorem box27686_26_gram998_run : box27686_26_gram997_left.bind (run row27686Orientation.signs 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251) = box27686_26_gram998_run0 :=
  box27686_26_gram998_run0_eq

def box27686_26_gram998 : Tree 12 := .close 18 0xa84184a08490983084a58493a0838073a0729832873285a154a182a1a471a371a271a251
private theorem box27686_26_gram998_checked : box27686_26_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram998_run (by decide +kernel)

private def box27686_26_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram997_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram999_run0 : Option (Grid 12) := box27686_26_gram999_run0Rows.map Grid.ofRows
private theorem box27686_26_gram999_run0_eq : (box27686_26_gram997_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371)) = box27686_26_gram999_run0 := by decide +kernel

private theorem box27686_26_gram999_run : box27686_26_gram997_right.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371) = box27686_26_gram999_run0 :=
  box27686_26_gram999_run0_eq

def box27686_26_gram999 : Tree 12 := .close 7 0x874184909830807387a187a3a371
private theorem box27686_26_gram999_checked : box27686_26_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram999_run (by decide +kernel)

def box27686_26_gram997 : Tree 12 := .split 19 0x321092312130321082732130321021303210a321923082302130321091732173437132717031 1 10 (39000603088564) box27686_26_gram998 box27686_26_gram999
private theorem box27686_26_gram997_checked : box27686_26_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram997_run box27686_26_gram997_left_eq box27686_26_gram997_right_eq box27686_26_gram998_checked box27686_26_gram999_checked

def box27686_26_gram993 : Tree 12 := .split 7 0x3210a25121303210213084713271 3 7 (55482367131839) box27686_26_gram994 box27686_26_gram997
private theorem box27686_26_gram993_checked : box27686_26_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram993_run box27686_26_gram993_left_eq box27686_26_gram993_right_eq box27686_26_gram994_checked box27686_26_gram997_checked

private def box27686_26_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram992_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_26_gram1000_run0 : Option (Grid 12) := box27686_26_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1000_run0_eq : (box27686_26_gram992_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_26_gram1000_run0 := by decide +kernel

private theorem box27686_26_gram1000_run : box27686_26_gram992_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_26_gram1000_run0 :=
  box27686_26_gram1000_run0_eq

def box27686_26_gram1000 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_26_gram1000_checked : box27686_26_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram992_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1000_run (by decide +kernel)

def box27686_26_gram992 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram993 box27686_26_gram1000
private theorem box27686_26_gram992_checked : box27686_26_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram991_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram992_run box27686_26_gram992_left_eq box27686_26_gram992_right_eq box27686_26_gram993_checked box27686_26_gram1000_checked

private theorem box27686_26_gram1001_run : box27686_26_gram991_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram991_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram991_right

private def box27686_26_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram991_right 0 0 1 7 (-95266550921493) false).map Grid.toRows)
private def box27686_26_gram1001_left : Option (Grid 12) := box27686_26_gram1001_leftRows.map Grid.ofRows
private theorem box27686_26_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_26_gram991_right 0 0 1 7 (-95266550921493) false = box27686_26_gram1001_left := by decide +kernel

private def box27686_26_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram991_right 0 0 1 7 (-95266550921493) true).map Grid.toRows)
private def box27686_26_gram1001_right : Option (Grid 12) := box27686_26_gram1001_rightRows.map Grid.ofRows
private theorem box27686_26_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_26_gram991_right 0 0 1 7 (-95266550921493) true = box27686_26_gram1001_right := by decide +kernel

private def box27686_26_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1001_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371))).map Grid.toRows)
private def box27686_26_gram1002_run0 : Option (Grid 12) := box27686_26_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1002_run0_eq : (box27686_26_gram1001_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371)) = box27686_26_gram1002_run0 := by decide +kernel

private theorem box27686_26_gram1002_run : box27686_26_gram1001_left.bind (run row27686Orientation.signs 5 0xa341435154a1a4714371) = box27686_26_gram1002_run0 :=
  box27686_26_gram1002_run0_eq

private def box27686_26_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1002_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1002_left : Option (Grid 12) := box27686_26_gram1002_leftRows.map Grid.ofRows
private theorem box27686_26_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1002_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1002_left := by decide +kernel

private def box27686_26_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1002_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1002_right : Option (Grid 12) := box27686_26_gram1002_rightRows.map Grid.ofRows
private theorem box27686_26_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1002_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1002_right := by decide +kernel

private def box27686_26_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1002_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram1003_run0 : Option (Grid 12) := box27686_26_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1003_run0_eq : (box27686_26_gram1002_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram1003_run0 := by decide +kernel

private theorem box27686_26_gram1003_run : box27686_26_gram1002_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram1003_run0 :=
  box27686_26_gram1003_run0_eq

private def box27686_26_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1003_run0 0 0 1 10 (61637225061036) false).map Grid.toRows)
private def box27686_26_gram1003_left : Option (Grid 12) := box27686_26_gram1003_leftRows.map Grid.ofRows
private theorem box27686_26_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1003_run0 0 0 1 10 (61637225061036) false = box27686_26_gram1003_left := by decide +kernel

private def box27686_26_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1003_run0 0 0 1 10 (61637225061036) true).map Grid.toRows)
private def box27686_26_gram1003_right : Option (Grid 12) := box27686_26_gram1003_rightRows.map Grid.ofRows
private theorem box27686_26_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1003_run0 0 0 1 10 (61637225061036) true = box27686_26_gram1003_right := by decide +kernel

private def box27686_26_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1003_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram1004_run0 : Option (Grid 12) := box27686_26_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1004_run0_eq : (box27686_26_gram1003_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371)) = box27686_26_gram1004_run0 := by decide +kernel

private theorem box27686_26_gram1004_run : box27686_26_gram1003_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371) = box27686_26_gram1004_run0 :=
  box27686_26_gram1004_run0_eq

def box27686_26_gram1004 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a371
private theorem box27686_26_gram1004_checked : box27686_26_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1004_run (by decide +kernel)

private def box27686_26_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1003_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram1005_run0 : Option (Grid 12) := box27686_26_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1005_run0_eq : (box27686_26_gram1003_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371)) = box27686_26_gram1005_run0 := by decide +kernel

private theorem box27686_26_gram1005_run : box27686_26_gram1003_right.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a371) = box27686_26_gram1005_run0 :=
  box27686_26_gram1005_run0_eq

def box27686_26_gram1005 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a371
private theorem box27686_26_gram1005_checked : box27686_26_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1003_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1005_run (by decide +kernel)

def box27686_26_gram1003 : Tree 12 := .split 1 0x7031 1 10 (61637225061036) box27686_26_gram1004 box27686_26_gram1005
private theorem box27686_26_gram1003_checked : box27686_26_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1002_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1003_run box27686_26_gram1003_left_eq box27686_26_gram1003_right_eq box27686_26_gram1004_checked box27686_26_gram1005_checked

private def box27686_26_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1002_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram1006_run0 : Option (Grid 12) := box27686_26_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1006_run0_eq : (box27686_26_gram1002_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram1006_run0 := by decide +kernel

private theorem box27686_26_gram1006_run : box27686_26_gram1002_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram1006_run0 :=
  box27686_26_gram1006_run0_eq

private def box27686_26_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1006_run0 0 0 1 10 (61637225061036) false).map Grid.toRows)
private def box27686_26_gram1006_left : Option (Grid 12) := box27686_26_gram1006_leftRows.map Grid.ofRows
private theorem box27686_26_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1006_run0 0 0 1 10 (61637225061036) false = box27686_26_gram1006_left := by decide +kernel

private def box27686_26_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1006_run0 0 0 1 10 (61637225061036) true).map Grid.toRows)
private def box27686_26_gram1006_right : Option (Grid 12) := box27686_26_gram1006_rightRows.map Grid.ofRows
private theorem box27686_26_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1006_run0 0 0 1 10 (61637225061036) true = box27686_26_gram1006_right := by decide +kernel

private def box27686_26_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1006_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram1007_run0 : Option (Grid 12) := box27686_26_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1007_run0_eq : (box27686_26_gram1006_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371)) = box27686_26_gram1007_run0 := by decide +kernel

private theorem box27686_26_gram1007_run : box27686_26_gram1006_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371) = box27686_26_gram1007_run0 :=
  box27686_26_gram1007_run0_eq

def box27686_26_gram1007 : Tree 12 := .close 8 0x8741849098308173807387a187a3a371
private theorem box27686_26_gram1007_checked : box27686_26_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1006_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1007_run (by decide +kernel)

private def box27686_26_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1006_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_26_gram1008_run0 : Option (Grid 12) := box27686_26_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1008_run0_eq : (box27686_26_gram1006_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371)) = box27686_26_gram1008_run0 := by decide +kernel

private theorem box27686_26_gram1008_run : box27686_26_gram1006_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371) = box27686_26_gram1008_run0 :=
  box27686_26_gram1008_run0_eq

def box27686_26_gram1008 : Tree 12 := .close 8 0x87418490983084a7807387a187a3a371
private theorem box27686_26_gram1008_checked : box27686_26_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1008_run (by decide +kernel)

def box27686_26_gram1006 : Tree 12 := .split 1 0x7031 1 10 (61637225061036) box27686_26_gram1007 box27686_26_gram1008
private theorem box27686_26_gram1006_checked : box27686_26_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1002_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1006_run box27686_26_gram1006_left_eq box27686_26_gram1006_right_eq box27686_26_gram1007_checked box27686_26_gram1008_checked

def box27686_26_gram1002 : Tree 12 := .split 5 0xa341435154a1a4714371 3 7 (55482367131839) box27686_26_gram1003 box27686_26_gram1006
private theorem box27686_26_gram1002_checked : box27686_26_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1001_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1002_run box27686_26_gram1002_left_eq box27686_26_gram1002_right_eq box27686_26_gram1003_checked box27686_26_gram1006_checked

private def box27686_26_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1001_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_26_gram1009_run0 : Option (Grid 12) := box27686_26_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1009_run0_eq : (box27686_26_gram1001_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_26_gram1009_run0 := by decide +kernel

private theorem box27686_26_gram1009_run : box27686_26_gram1001_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_26_gram1009_run0 :=
  box27686_26_gram1009_run0_eq

private def box27686_26_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1009_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1009_left : Option (Grid 12) := box27686_26_gram1009_leftRows.map Grid.ofRows
private theorem box27686_26_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1009_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1009_left := by decide +kernel

private def box27686_26_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1009_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1009_right : Option (Grid 12) := box27686_26_gram1009_rightRows.map Grid.ofRows
private theorem box27686_26_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1009_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1009_right := by decide +kernel

private def box27686_26_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1009_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1010_run0 : Option (Grid 12) := box27686_26_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1010_run0_eq : (box27686_26_gram1009_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_26_gram1010_run0 := by decide +kernel

private theorem box27686_26_gram1010_run : box27686_26_gram1009_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_26_gram1010_run0 :=
  box27686_26_gram1010_run0_eq

def box27686_26_gram1010 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_26_gram1010_checked : box27686_26_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1009_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1010_run (by decide +kernel)

private def box27686_26_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1009_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1011_run0 : Option (Grid 12) := box27686_26_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1011_run0_eq : (box27686_26_gram1009_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_26_gram1011_run0 := by decide +kernel

private theorem box27686_26_gram1011_run : box27686_26_gram1009_right.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_26_gram1011_run0 :=
  box27686_26_gram1011_run0_eq

def box27686_26_gram1011 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_26_gram1011_checked : box27686_26_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1009_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1011_run (by decide +kernel)

def box27686_26_gram1009 : Tree 12 := .split 2 0xa4718471 3 7 (55482367131839) box27686_26_gram1010 box27686_26_gram1011
private theorem box27686_26_gram1009_checked : box27686_26_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1001_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1009_run box27686_26_gram1009_left_eq box27686_26_gram1009_right_eq box27686_26_gram1010_checked box27686_26_gram1011_checked

def box27686_26_gram1001 : Tree 12 := .split 0 0x0 1 7 (-95266550921493) box27686_26_gram1002 box27686_26_gram1009
private theorem box27686_26_gram1001_checked : box27686_26_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram991_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1001_run box27686_26_gram1001_left_eq box27686_26_gram1001_right_eq box27686_26_gram1002_checked box27686_26_gram1009_checked

def box27686_26_gram991 : Tree 12 := .split 0 0x0 1 10 (50318914074800) box27686_26_gram992 box27686_26_gram1001
private theorem box27686_26_gram991_checked : box27686_26_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram977_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram991_run box27686_26_gram991_left_eq box27686_26_gram991_right_eq box27686_26_gram992_checked box27686_26_gram1001_checked

def box27686_26_gram977 : Tree 12 := .split 0 0x0 3 7 (43690605535665) box27686_26_gram978 box27686_26_gram991
theorem box27686_26_gram977_checked : box27686_26_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram976_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram977_run box27686_26_gram977_left_eq box27686_26_gram977_right_eq box27686_26_gram978_checked box27686_26_gram991_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
