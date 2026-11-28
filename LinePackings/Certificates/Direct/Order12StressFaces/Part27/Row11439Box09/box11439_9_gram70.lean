module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09.Bounds

/-! # Gram checks for row 11439 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_9_gram70_run : box11439_9_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram4_right

private def box11439_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram4_right 0 0 0 5 (113417175218204) false).map Grid.toRows)
private def box11439_9_gram70_left : Option (Grid 12) := box11439_9_gram70_leftRows.map Grid.ofRows
private theorem box11439_9_gram70_left_eq : splitChild? row11439Orientation.signs box11439_9_gram4_right 0 0 0 5 (113417175218204) false = box11439_9_gram70_left := by decide +kernel

private def box11439_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram4_right 0 0 0 5 (113417175218204) true).map Grid.toRows)
private def box11439_9_gram70_right : Option (Grid 12) := box11439_9_gram70_rightRows.map Grid.ofRows
private theorem box11439_9_gram70_right_eq : splitChild? row11439Orientation.signs box11439_9_gram4_right 0 0 0 5 (113417175218204) true = box11439_9_gram70_right := by decide +kernel

private theorem box11439_9_gram71_run : box11439_9_gram70_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram70_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram70_left

private def box11439_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram70_left 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram71_left : Option (Grid 12) := box11439_9_gram71_leftRows.map Grid.ofRows
private theorem box11439_9_gram71_left_eq : splitChild? row11439Orientation.signs box11439_9_gram70_left 0 0 3 5 (-69358615698396) false = box11439_9_gram71_left := by decide +kernel

private def box11439_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram70_left 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram71_right : Option (Grid 12) := box11439_9_gram71_rightRows.map Grid.ofRows
private theorem box11439_9_gram71_right_eq : splitChild? row11439Orientation.signs box11439_9_gram70_left 0 0 3 5 (-69358615698396) true = box11439_9_gram71_right := by decide +kernel

private theorem box11439_9_gram72_run : box11439_9_gram71_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram71_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram71_left

private def box11439_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram71_left 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram72_left : Option (Grid 12) := box11439_9_gram72_leftRows.map Grid.ofRows
private theorem box11439_9_gram72_left_eq : splitChild? row11439Orientation.signs box11439_9_gram71_left 0 0 3 10 (-69358615698396) false = box11439_9_gram72_left := by decide +kernel

private def box11439_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram71_left 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram72_right : Option (Grid 12) := box11439_9_gram72_rightRows.map Grid.ofRows
private theorem box11439_9_gram72_right_eq : splitChild? row11439Orientation.signs box11439_9_gram71_left 0 0 3 10 (-69358615698396) true = box11439_9_gram72_right := by decide +kernel

private def box11439_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram72_left.bind (run row11439Orientation.signs 2 0x85a3a753))).map Grid.toRows)
private def box11439_9_gram73_run0 : Option (Grid 12) := box11439_9_gram73_run0Rows.map Grid.ofRows
private theorem box11439_9_gram73_run0_eq : (box11439_9_gram72_left.bind (run row11439Orientation.signs 2 0x85a3a753)) = box11439_9_gram73_run0 := by decide +kernel

private theorem box11439_9_gram73_run : box11439_9_gram72_left.bind (run row11439Orientation.signs 2 0x85a3a753) = box11439_9_gram73_run0 :=
  box11439_9_gram73_run0_eq

private def box11439_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram73_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram73_left : Option (Grid 12) := box11439_9_gram73_leftRows.map Grid.ofRows
private theorem box11439_9_gram73_left_eq : splitChild? row11439Orientation.signs box11439_9_gram73_run0 0 0 0 5 (68367291040059) false = box11439_9_gram73_left := by decide +kernel

private def box11439_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram73_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram73_right : Option (Grid 12) := box11439_9_gram73_rightRows.map Grid.ofRows
private theorem box11439_9_gram73_right_eq : splitChild? row11439Orientation.signs box11439_9_gram73_run0 0 0 0 5 (68367291040059) true = box11439_9_gram73_right := by decide +kernel

private def box11439_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram73_left.bind (run row11439Orientation.signs 19 0x72a1213032a5a183a753a352a152a2713210a183a1528150213051203210a273213032102150))).map Grid.toRows)
private def box11439_9_gram74_run0 : Option (Grid 12) := box11439_9_gram74_run0Rows.map Grid.ofRows
private theorem box11439_9_gram74_run0_eq : (box11439_9_gram73_left.bind (run row11439Orientation.signs 19 0x72a1213032a5a183a753a352a152a2713210a183a1528150213051203210a273213032102150)) = box11439_9_gram74_run0 := by decide +kernel

private theorem box11439_9_gram74_run : box11439_9_gram73_left.bind (run row11439Orientation.signs 19 0x72a1213032a5a183a753a352a152a2713210a183a1528150213051203210a273213032102150) = box11439_9_gram74_run0 :=
  box11439_9_gram74_run0_eq

def box11439_9_gram74 : Tree 12 := .close 19 0x72a1213032a5a183a753a352a152a2713210a183a1528150213051203210a273213032102150
private theorem box11439_9_gram74_checked : box11439_9_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram74_run (by decide +kernel)

private theorem box11439_9_gram75_run : box11439_9_gram73_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram73_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram73_right

private def box11439_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram73_right 0 0 3 5 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram75_left : Option (Grid 12) := box11439_9_gram75_leftRows.map Grid.ofRows
private theorem box11439_9_gram75_left_eq : splitChild? row11439Orientation.signs box11439_9_gram73_right 0 0 3 5 (-92379220116637) false = box11439_9_gram75_left := by decide +kernel

private def box11439_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram73_right 0 0 3 5 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram75_right : Option (Grid 12) := box11439_9_gram75_rightRows.map Grid.ofRows
private theorem box11439_9_gram75_right_eq : splitChild? row11439Orientation.signs box11439_9_gram73_right 0 0 3 5 (-92379220116637) true = box11439_9_gram75_right := by decide +kernel

private def box11439_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram75_left.bind (run row11439Orientation.signs 22 0x10a3a183a1728172a152a052a27182302130321021a782a532a5a275a075a15485a3a1838173a75387535130))).map Grid.toRows)
private def box11439_9_gram76_run0 : Option (Grid 12) := box11439_9_gram76_run0Rows.map Grid.ofRows
private theorem box11439_9_gram76_run0_eq : (box11439_9_gram75_left.bind (run row11439Orientation.signs 22 0x10a3a183a1728172a152a052a27182302130321021a782a532a5a275a075a15485a3a1838173a75387535130)) = box11439_9_gram76_run0 := by decide +kernel

private theorem box11439_9_gram76_run : box11439_9_gram75_left.bind (run row11439Orientation.signs 22 0x10a3a183a1728172a152a052a27182302130321021a782a532a5a275a075a15485a3a1838173a75387535130) = box11439_9_gram76_run0 :=
  box11439_9_gram76_run0_eq

def box11439_9_gram76 : Tree 12 := .close 22 0x10a3a183a1728172a152a052a27182302130321021a782a532a5a275a075a15485a3a1838173a75387535130
private theorem box11439_9_gram76_checked : box11439_9_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram76_run (by decide +kernel)

private def box11439_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram75_right.bind (run row11439Orientation.signs 32 0x10a3a172a152a0525132a271a780a180817072302130321032a570a5a052a27121502130a1835183a7803270817070838073875385a0a07370838073875385a0a07370a570838753a052a27585a3a753))).map Grid.toRows)
private def box11439_9_gram77_run0 : Option (Grid 12) := box11439_9_gram77_run0Rows.map Grid.ofRows
private theorem box11439_9_gram77_run0_eq : (box11439_9_gram75_right.bind (run row11439Orientation.signs 32 0x10a3a172a152a0525132a271a780a180817072302130321032a570a5a052a27121502130a1835183a7803270817070838073875385a0a07370838073875385a0a07370a570838753a052a27585a3a753)) = box11439_9_gram77_run0 := by decide +kernel

private def box11439_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram77_run0.bind (run row11439Orientation.signs 8 0x10a3a172a152a0525132a271a780a180))).map Grid.toRows)
private def box11439_9_gram77_run32 : Option (Grid 12) := box11439_9_gram77_run32Rows.map Grid.ofRows
private theorem box11439_9_gram77_run32_eq : (box11439_9_gram77_run0.bind (run row11439Orientation.signs 8 0x10a3a172a152a0525132a271a780a180)) = box11439_9_gram77_run32 := by decide +kernel

private theorem box11439_9_gram77_run : box11439_9_gram75_right.bind (run row11439Orientation.signs 40 0x10a3a172a152a0525132a271a780a180817072302130321032a570a5a052a27121502130a1835183a7803270817070838073875385a0a07370838073875385a0a07370a570838753a052a27585a3a753) = box11439_9_gram77_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0x10a3a172a152a0525132a271a780a180817072302130321032a570a5a052a27121502130a1835183a7803270817070838073875385a0a07370838073875385a0a07370a570838753a052a27585a3a753 box11439_9_gram77_run0_eq (box11439_9_gram77_run32_eq)

def box11439_9_gram77 : Tree 12 := .close 40 0x10a3a172a152a0525132a271a780a180817072302130321032a570a5a052a27121502130a1835183a7803270817070838073875385a0a07370838073875385a0a07370a570838753a052a27585a3a753
private theorem box11439_9_gram77_checked : box11439_9_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram77_run (by decide +kernel)

def box11439_9_gram75 : Tree 12 := .split 0 0x0 3 5 (-92379220116637) box11439_9_gram76 box11439_9_gram77
private theorem box11439_9_gram75_checked : box11439_9_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram75_run box11439_9_gram75_left_eq box11439_9_gram75_right_eq box11439_9_gram76_checked box11439_9_gram77_checked

def box11439_9_gram73 : Tree 12 := .split 2 0x85a3a753 0 5 (68367291040059) box11439_9_gram74 box11439_9_gram75
private theorem box11439_9_gram73_checked : box11439_9_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram73_run box11439_9_gram73_left_eq box11439_9_gram73_right_eq box11439_9_gram74_checked box11439_9_gram75_checked

private def box11439_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753))).map Grid.toRows)
private def box11439_9_gram78_run0 : Option (Grid 12) := box11439_9_gram78_run0Rows.map Grid.ofRows
private theorem box11439_9_gram78_run0_eq : (box11439_9_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753)) = box11439_9_gram78_run0 := by decide +kernel

private theorem box11439_9_gram78_run : box11439_9_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753) = box11439_9_gram78_run0 :=
  box11439_9_gram78_run0_eq

private def box11439_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram78_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram78_left : Option (Grid 12) := box11439_9_gram78_leftRows.map Grid.ofRows
private theorem box11439_9_gram78_left_eq : splitChild? row11439Orientation.signs box11439_9_gram78_run0 0 0 0 5 (68367291040059) false = box11439_9_gram78_left := by decide +kernel

private def box11439_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram78_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram78_right : Option (Grid 12) := box11439_9_gram78_rightRows.map Grid.ofRows
private theorem box11439_9_gram78_right_eq : splitChild? row11439Orientation.signs box11439_9_gram78_run0 0 0 0 5 (68367291040059) true = box11439_9_gram78_right := by decide +kernel

private def box11439_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_9_gram79_run0 : Option (Grid 12) := box11439_9_gram79_run0Rows.map Grid.ofRows
private theorem box11439_9_gram79_run0_eq : (box11439_9_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_9_gram79_run0 := by decide +kernel

private theorem box11439_9_gram79_run : box11439_9_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_9_gram79_run0 :=
  box11439_9_gram79_run0_eq

def box11439_9_gram79 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_9_gram79_checked : box11439_9_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram79_run (by decide +kernel)

private def box11439_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_9_gram80_run0 : Option (Grid 12) := box11439_9_gram80_run0Rows.map Grid.ofRows
private theorem box11439_9_gram80_run0_eq : (box11439_9_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_9_gram80_run0 := by decide +kernel

private theorem box11439_9_gram80_run : box11439_9_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_9_gram80_run0 :=
  box11439_9_gram80_run0_eq

def box11439_9_gram80 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_9_gram80_checked : box11439_9_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram80_run (by decide +kernel)

def box11439_9_gram78 : Tree 12 := .split 6 0xa043403143a5a275a083a753 0 5 (68367291040059) box11439_9_gram79 box11439_9_gram80
private theorem box11439_9_gram78_checked : box11439_9_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram78_run box11439_9_gram78_left_eq box11439_9_gram78_right_eq box11439_9_gram79_checked box11439_9_gram80_checked

def box11439_9_gram72 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box11439_9_gram73 box11439_9_gram78
private theorem box11439_9_gram72_checked : box11439_9_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram72_run box11439_9_gram72_left_eq box11439_9_gram72_right_eq box11439_9_gram73_checked box11439_9_gram78_checked

private theorem box11439_9_gram81_run : box11439_9_gram71_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram71_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram71_right

private def box11439_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram71_right 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram81_left : Option (Grid 12) := box11439_9_gram81_leftRows.map Grid.ofRows
private theorem box11439_9_gram81_left_eq : splitChild? row11439Orientation.signs box11439_9_gram71_right 0 0 3 10 (-69358615698396) false = box11439_9_gram81_left := by decide +kernel

private def box11439_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram71_right 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram81_right : Option (Grid 12) := box11439_9_gram81_rightRows.map Grid.ofRows
private theorem box11439_9_gram81_right_eq : splitChild? row11439Orientation.signs box11439_9_gram71_right 0 0 3 10 (-69358615698396) true = box11439_9_gram81_right := by decide +kernel

private theorem box11439_9_gram82_run : box11439_9_gram81_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram81_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram81_left

private def box11439_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram81_left 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram82_left : Option (Grid 12) := box11439_9_gram82_leftRows.map Grid.ofRows
private theorem box11439_9_gram82_left_eq : splitChild? row11439Orientation.signs box11439_9_gram81_left 0 0 0 5 (68367291040059) false = box11439_9_gram82_left := by decide +kernel

private def box11439_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram81_left 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram82_right : Option (Grid 12) := box11439_9_gram82_rightRows.map Grid.ofRows
private theorem box11439_9_gram82_right_eq : splitChild? row11439Orientation.signs box11439_9_gram81_left 0 0 0 5 (68367291040059) true = box11439_9_gram82_right := by decide +kernel

private def box11439_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_9_gram83_run0 : Option (Grid 12) := box11439_9_gram83_run0Rows.map Grid.ofRows
private theorem box11439_9_gram83_run0_eq : (box11439_9_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_9_gram83_run0 := by decide +kernel

private theorem box11439_9_gram83_run : box11439_9_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_9_gram83_run0 :=
  box11439_9_gram83_run0_eq

def box11439_9_gram83 : Tree 12 := .close 3 0x312021505130
private theorem box11439_9_gram83_checked : box11439_9_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram83_run (by decide +kernel)

private def box11439_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram82_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130))).map Grid.toRows)
private def box11439_9_gram84_run0 : Option (Grid 12) := box11439_9_gram84_run0Rows.map Grid.ofRows
private theorem box11439_9_gram84_run0_eq : (box11439_9_gram82_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130)) = box11439_9_gram84_run0 := by decide +kernel

private theorem box11439_9_gram84_run : box11439_9_gram82_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130) = box11439_9_gram84_run0 :=
  box11439_9_gram84_run0_eq

private def box11439_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram84_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram84_left : Option (Grid 12) := box11439_9_gram84_leftRows.map Grid.ofRows
private theorem box11439_9_gram84_left_eq : splitChild? row11439Orientation.signs box11439_9_gram84_run0 0 0 3 5 (-46338011280155) false = box11439_9_gram84_left := by decide +kernel

private def box11439_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram84_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram84_right : Option (Grid 12) := box11439_9_gram84_rightRows.map Grid.ofRows
private theorem box11439_9_gram84_right_eq : splitChild? row11439Orientation.signs box11439_9_gram84_run0 0 0 3 5 (-46338011280155) true = box11439_9_gram84_right := by decide +kernel

private def box11439_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram84_left.bind (run row11439Orientation.signs 2 0x42537053))).map Grid.toRows)
private def box11439_9_gram85_run0 : Option (Grid 12) := box11439_9_gram85_run0Rows.map Grid.ofRows
private theorem box11439_9_gram85_run0_eq : (box11439_9_gram84_left.bind (run row11439Orientation.signs 2 0x42537053)) = box11439_9_gram85_run0 := by decide +kernel

private theorem box11439_9_gram85_run : box11439_9_gram84_left.bind (run row11439Orientation.signs 2 0x42537053) = box11439_9_gram85_run0 :=
  box11439_9_gram85_run0_eq

private def box11439_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram85_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram85_left : Option (Grid 12) := box11439_9_gram85_leftRows.map Grid.ofRows
private theorem box11439_9_gram85_left_eq : splitChild? row11439Orientation.signs box11439_9_gram85_run0 0 0 3 10 (-92379220116637) false = box11439_9_gram85_left := by decide +kernel

private def box11439_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram85_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram85_right : Option (Grid 12) := box11439_9_gram85_rightRows.map Grid.ofRows
private theorem box11439_9_gram85_right_eq : splitChild? row11439Orientation.signs box11439_9_gram85_run0 0 0 3 10 (-92379220116637) true = box11439_9_gram85_right := by decide +kernel

private def box11439_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram85_left.bind (run row11439Orientation.signs 5 0xa073708387a385a3a753))).map Grid.toRows)
private def box11439_9_gram86_run0 : Option (Grid 12) := box11439_9_gram86_run0Rows.map Grid.ofRows
private theorem box11439_9_gram86_run0_eq : (box11439_9_gram85_left.bind (run row11439Orientation.signs 5 0xa073708387a385a3a753)) = box11439_9_gram86_run0 := by decide +kernel

private theorem box11439_9_gram86_run : box11439_9_gram85_left.bind (run row11439Orientation.signs 5 0xa073708387a385a3a753) = box11439_9_gram86_run0 :=
  box11439_9_gram86_run0_eq

private def box11439_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram86_run0 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11439_9_gram86_left : Option (Grid 12) := box11439_9_gram86_leftRows.map Grid.ofRows
private theorem box11439_9_gram86_left_eq : splitChild? row11439Orientation.signs box11439_9_gram86_run0 0 0 0 5 (90892233129131) false = box11439_9_gram86_left := by decide +kernel

private def box11439_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram86_run0 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11439_9_gram86_right : Option (Grid 12) := box11439_9_gram86_rightRows.map Grid.ofRows
private theorem box11439_9_gram86_right_eq : splitChild? row11439Orientation.signs box11439_9_gram86_run0 0 0 0 5 (90892233129131) true = box11439_9_gram86_right := by decide +kernel

private def box11439_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram86_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130))).map Grid.toRows)
private def box11439_9_gram87_run0 : Option (Grid 12) := box11439_9_gram87_run0Rows.map Grid.ofRows
private theorem box11439_9_gram87_run0_eq : (box11439_9_gram86_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130)) = box11439_9_gram87_run0 := by decide +kernel

private theorem box11439_9_gram87_run : box11439_9_gram86_left.bind (run row11439Orientation.signs 9 0xa052a27121303210a183a053815021505130) = box11439_9_gram87_run0 :=
  box11439_9_gram87_run0_eq

def box11439_9_gram87 : Tree 12 := .close 9 0xa052a27121303210a183a053815021505130
private theorem box11439_9_gram87_checked : box11439_9_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram87_run (by decide +kernel)

private def box11439_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram86_right.bind (run row11439Orientation.signs 6 0xa052a271a183a05381505130))).map Grid.toRows)
private def box11439_9_gram88_run0 : Option (Grid 12) := box11439_9_gram88_run0Rows.map Grid.ofRows
private theorem box11439_9_gram88_run0_eq : (box11439_9_gram86_right.bind (run row11439Orientation.signs 6 0xa052a271a183a05381505130)) = box11439_9_gram88_run0 := by decide +kernel

private theorem box11439_9_gram88_run : box11439_9_gram86_right.bind (run row11439Orientation.signs 6 0xa052a271a183a05381505130) = box11439_9_gram88_run0 :=
  box11439_9_gram88_run0_eq

def box11439_9_gram88 : Tree 12 := .close 6 0xa052a271a183a05381505130
private theorem box11439_9_gram88_checked : box11439_9_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram86_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram88_run (by decide +kernel)

def box11439_9_gram86 : Tree 12 := .split 5 0xa073708387a385a3a753 0 5 (90892233129131) box11439_9_gram87 box11439_9_gram88
private theorem box11439_9_gram86_checked : box11439_9_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram86_run box11439_9_gram86_left_eq box11439_9_gram86_right_eq box11439_9_gram87_checked box11439_9_gram88_checked

private def box11439_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram85_right.bind (run row11439Orientation.signs 9 0x312032a5a2733241213043a532a5a273a753))).map Grid.toRows)
private def box11439_9_gram89_run0 : Option (Grid 12) := box11439_9_gram89_run0Rows.map Grid.ofRows
private theorem box11439_9_gram89_run0_eq : (box11439_9_gram85_right.bind (run row11439Orientation.signs 9 0x312032a5a2733241213043a532a5a273a753)) = box11439_9_gram89_run0 := by decide +kernel

private theorem box11439_9_gram89_run : box11439_9_gram85_right.bind (run row11439Orientation.signs 9 0x312032a5a2733241213043a532a5a273a753) = box11439_9_gram89_run0 :=
  box11439_9_gram89_run0_eq

def box11439_9_gram89 : Tree 12 := .close 9 0x312032a5a2733241213043a532a5a273a753
private theorem box11439_9_gram89_checked : box11439_9_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram89_run (by decide +kernel)

def box11439_9_gram85 : Tree 12 := .split 2 0x42537053 3 10 (-92379220116637) box11439_9_gram86 box11439_9_gram89
private theorem box11439_9_gram85_checked : box11439_9_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram85_run box11439_9_gram85_left_eq box11439_9_gram85_right_eq box11439_9_gram86_checked box11439_9_gram89_checked

private def box11439_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_9_gram90_run0 : Option (Grid 12) := box11439_9_gram90_run0Rows.map Grid.ofRows
private theorem box11439_9_gram90_run0_eq : (box11439_9_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_9_gram90_run0 := by decide +kernel

private theorem box11439_9_gram90_run : box11439_9_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_9_gram90_run0 :=
  box11439_9_gram90_run0_eq

def box11439_9_gram90 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_9_gram90_checked : box11439_9_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram90_run (by decide +kernel)

def box11439_9_gram84 : Tree 12 := .split 7 0x3210213032102130321021505130 3 5 (-46338011280155) box11439_9_gram85 box11439_9_gram90
private theorem box11439_9_gram84_checked : box11439_9_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram84_run box11439_9_gram84_left_eq box11439_9_gram84_right_eq box11439_9_gram85_checked box11439_9_gram90_checked

def box11439_9_gram82 : Tree 12 := .split 0 0x0 0 5 (68367291040059) box11439_9_gram83 box11439_9_gram84
private theorem box11439_9_gram82_checked : box11439_9_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram82_run box11439_9_gram82_left_eq box11439_9_gram82_right_eq box11439_9_gram83_checked box11439_9_gram84_checked

private theorem box11439_9_gram91_run : box11439_9_gram81_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram81_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram81_right

private def box11439_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram81_right 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11439_9_gram91_left : Option (Grid 12) := box11439_9_gram91_leftRows.map Grid.ofRows
private theorem box11439_9_gram91_left_eq : splitChild? row11439Orientation.signs box11439_9_gram81_right 0 0 0 5 (68367291040059) false = box11439_9_gram91_left := by decide +kernel

private def box11439_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram81_right 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11439_9_gram91_right : Option (Grid 12) := box11439_9_gram91_rightRows.map Grid.ofRows
private theorem box11439_9_gram91_right_eq : splitChild? row11439Orientation.signs box11439_9_gram81_right 0 0 0 5 (68367291040059) true = box11439_9_gram91_right := by decide +kernel

private def box11439_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_9_gram92_run0 : Option (Grid 12) := box11439_9_gram92_run0Rows.map Grid.ofRows
private theorem box11439_9_gram92_run0_eq : (box11439_9_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_9_gram92_run0 := by decide +kernel

private theorem box11439_9_gram92_run : box11439_9_gram91_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_9_gram92_run0 :=
  box11439_9_gram92_run0_eq

def box11439_9_gram92 : Tree 12 := .close 3 0x312021505130
private theorem box11439_9_gram92_checked : box11439_9_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram92_run (by decide +kernel)

private def box11439_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130))).map Grid.toRows)
private def box11439_9_gram93_run0 : Option (Grid 12) := box11439_9_gram93_run0Rows.map Grid.ofRows
private theorem box11439_9_gram93_run0_eq : (box11439_9_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130)) = box11439_9_gram93_run0 := by decide +kernel

private theorem box11439_9_gram93_run : box11439_9_gram91_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130) = box11439_9_gram93_run0 :=
  box11439_9_gram93_run0_eq

private def box11439_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram93_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram93_left : Option (Grid 12) := box11439_9_gram93_leftRows.map Grid.ofRows
private theorem box11439_9_gram93_left_eq : splitChild? row11439Orientation.signs box11439_9_gram93_run0 0 0 3 5 (-46338011280155) false = box11439_9_gram93_left := by decide +kernel

private def box11439_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram93_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram93_right : Option (Grid 12) := box11439_9_gram93_rightRows.map Grid.ofRows
private theorem box11439_9_gram93_right_eq : splitChild? row11439Orientation.signs box11439_9_gram93_run0 0 0 3 5 (-46338011280155) true = box11439_9_gram93_right := by decide +kernel

private def box11439_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram93_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253))).map Grid.toRows)
private def box11439_9_gram94_run0 : Option (Grid 12) := box11439_9_gram94_run0Rows.map Grid.ofRows
private theorem box11439_9_gram94_run0_eq : (box11439_9_gram93_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253)) = box11439_9_gram94_run0 := by decide +kernel

private theorem box11439_9_gram94_run : box11439_9_gram93_left.bind (run row11439Orientation.signs 7 0x3241213043a532a5a275a7534253) = box11439_9_gram94_run0 :=
  box11439_9_gram94_run0_eq

def box11439_9_gram94 : Tree 12 := .close 7 0x3241213043a532a5a275a7534253
private theorem box11439_9_gram94_checked : box11439_9_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram94_run (by decide +kernel)

private def box11439_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram93_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_9_gram95_run0 : Option (Grid 12) := box11439_9_gram95_run0Rows.map Grid.ofRows
private theorem box11439_9_gram95_run0_eq : (box11439_9_gram93_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_9_gram95_run0 := by decide +kernel

private theorem box11439_9_gram95_run : box11439_9_gram93_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_9_gram95_run0 :=
  box11439_9_gram95_run0_eq

def box11439_9_gram95 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_9_gram95_checked : box11439_9_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram95_run (by decide +kernel)

def box11439_9_gram93 : Tree 12 := .split 7 0x3210213032102130321021505130 3 5 (-46338011280155) box11439_9_gram94 box11439_9_gram95
private theorem box11439_9_gram93_checked : box11439_9_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram93_run box11439_9_gram93_left_eq box11439_9_gram93_right_eq box11439_9_gram94_checked box11439_9_gram95_checked

def box11439_9_gram91 : Tree 12 := .split 0 0x0 0 5 (68367291040059) box11439_9_gram92 box11439_9_gram93
private theorem box11439_9_gram91_checked : box11439_9_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram91_run box11439_9_gram91_left_eq box11439_9_gram91_right_eq box11439_9_gram92_checked box11439_9_gram93_checked

def box11439_9_gram81 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box11439_9_gram82 box11439_9_gram91
private theorem box11439_9_gram81_checked : box11439_9_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram81_run box11439_9_gram81_left_eq box11439_9_gram81_right_eq box11439_9_gram82_checked box11439_9_gram91_checked

def box11439_9_gram71 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box11439_9_gram72 box11439_9_gram81
private theorem box11439_9_gram71_checked : box11439_9_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram71_run box11439_9_gram71_left_eq box11439_9_gram71_right_eq box11439_9_gram72_checked box11439_9_gram81_checked

private theorem box11439_9_gram96_run : box11439_9_gram70_right.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram70_right :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram70_right

private def box11439_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram70_right 0 0 3 5 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram96_left : Option (Grid 12) := box11439_9_gram96_leftRows.map Grid.ofRows
private theorem box11439_9_gram96_left_eq : splitChild? row11439Orientation.signs box11439_9_gram70_right 0 0 3 5 (-69358615698396) false = box11439_9_gram96_left := by decide +kernel

private def box11439_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram70_right 0 0 3 5 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram96_right : Option (Grid 12) := box11439_9_gram96_rightRows.map Grid.ofRows
private theorem box11439_9_gram96_right_eq : splitChild? row11439Orientation.signs box11439_9_gram70_right 0 0 3 5 (-69358615698396) true = box11439_9_gram96_right := by decide +kernel

private def box11439_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram96_left.bind (run row11439Orientation.signs 15 0xa043a0525042403142504310a24350434031324043104253405340314350))).map Grid.toRows)
private def box11439_9_gram97_run0 : Option (Grid 12) := box11439_9_gram97_run0Rows.map Grid.ofRows
private theorem box11439_9_gram97_run0_eq : (box11439_9_gram96_left.bind (run row11439Orientation.signs 15 0xa043a0525042403142504310a24350434031324043104253405340314350)) = box11439_9_gram97_run0 := by decide +kernel

private theorem box11439_9_gram97_run : box11439_9_gram96_left.bind (run row11439Orientation.signs 15 0xa043a0525042403142504310a24350434031324043104253405340314350) = box11439_9_gram97_run0 :=
  box11439_9_gram97_run0_eq

def box11439_9_gram97 : Tree 12 := .close 15 0xa043a0525042403142504310a24350434031324043104253405340314350
private theorem box11439_9_gram97_checked : box11439_9_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram96_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram97_run (by decide +kernel)

private def box11439_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram96_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_9_gram98_run0 : Option (Grid 12) := box11439_9_gram98_run0Rows.map Grid.ofRows
private theorem box11439_9_gram98_run0_eq : (box11439_9_gram96_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_9_gram98_run0 := by decide +kernel

private theorem box11439_9_gram98_run : box11439_9_gram96_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_9_gram98_run0 :=
  box11439_9_gram98_run0_eq

private def box11439_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram98_run0 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box11439_9_gram98_left : Option (Grid 12) := box11439_9_gram98_leftRows.map Grid.ofRows
private theorem box11439_9_gram98_left_eq : splitChild? row11439Orientation.signs box11439_9_gram98_run0 0 0 3 10 (-69358615698396) false = box11439_9_gram98_left := by decide +kernel

private def box11439_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram98_run0 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box11439_9_gram98_right : Option (Grid 12) := box11439_9_gram98_rightRows.map Grid.ofRows
private theorem box11439_9_gram98_right_eq : splitChild? row11439Orientation.signs box11439_9_gram98_run0 0 0 3 10 (-69358615698396) true = box11439_9_gram98_right := by decide +kernel

private theorem box11439_9_gram99_run : box11439_9_gram98_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram98_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram98_left

private def box11439_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram98_left 0 0 0 5 (158467059396349) false).map Grid.toRows)
private def box11439_9_gram99_left : Option (Grid 12) := box11439_9_gram99_leftRows.map Grid.ofRows
private theorem box11439_9_gram99_left_eq : splitChild? row11439Orientation.signs box11439_9_gram98_left 0 0 0 5 (158467059396349) false = box11439_9_gram99_left := by decide +kernel

private def box11439_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram98_left 0 0 0 5 (158467059396349) true).map Grid.toRows)
private def box11439_9_gram99_right : Option (Grid 12) := box11439_9_gram99_rightRows.map Grid.ofRows
private theorem box11439_9_gram99_right_eq : splitChild? row11439Orientation.signs box11439_9_gram98_left 0 0 0 5 (158467059396349) true = box11439_9_gram99_right := by decide +kernel

private def box11439_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram99_left.bind (run row11439Orientation.signs 4 0x4031435040314350))).map Grid.toRows)
private def box11439_9_gram100_run0 : Option (Grid 12) := box11439_9_gram100_run0Rows.map Grid.ofRows
private theorem box11439_9_gram100_run0_eq : (box11439_9_gram99_left.bind (run row11439Orientation.signs 4 0x4031435040314350)) = box11439_9_gram100_run0 := by decide +kernel

private theorem box11439_9_gram100_run : box11439_9_gram99_left.bind (run row11439Orientation.signs 4 0x4031435040314350) = box11439_9_gram100_run0 :=
  box11439_9_gram100_run0_eq

private def box11439_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram100_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram100_left : Option (Grid 12) := box11439_9_gram100_leftRows.map Grid.ofRows
private theorem box11439_9_gram100_left_eq : splitChild? row11439Orientation.signs box11439_9_gram100_run0 0 0 3 5 (-46338011280155) false = box11439_9_gram100_left := by decide +kernel

private def box11439_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram100_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram100_right : Option (Grid 12) := box11439_9_gram100_rightRows.map Grid.ofRows
private theorem box11439_9_gram100_right_eq : splitChild? row11439Orientation.signs box11439_9_gram100_run0 0 0 3 5 (-46338011280155) true = box11439_9_gram100_right := by decide +kernel

private def box11439_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram100_left.bind (run row11439Orientation.signs 20 0x432032a54253a2433241403142502130432032a5a243403132704250431042537053405340314350))).map Grid.toRows)
private def box11439_9_gram101_run0 : Option (Grid 12) := box11439_9_gram101_run0Rows.map Grid.ofRows
private theorem box11439_9_gram101_run0_eq : (box11439_9_gram100_left.bind (run row11439Orientation.signs 20 0x432032a54253a2433241403142502130432032a5a243403132704250431042537053405340314350)) = box11439_9_gram101_run0 := by decide +kernel

private theorem box11439_9_gram101_run : box11439_9_gram100_left.bind (run row11439Orientation.signs 20 0x432032a54253a2433241403142502130432032a5a243403132704250431042537053405340314350) = box11439_9_gram101_run0 :=
  box11439_9_gram101_run0_eq

def box11439_9_gram101 : Tree 12 := .close 20 0x432032a54253a2433241403142502130432032a5a243403132704250431042537053405340314350
private theorem box11439_9_gram101_checked : box11439_9_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram101_run (by decide +kernel)

private def box11439_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram100_right.bind (run row11439Orientation.signs 1 0x7053))).map Grid.toRows)
private def box11439_9_gram102_run0 : Option (Grid 12) := box11439_9_gram102_run0Rows.map Grid.ofRows
private theorem box11439_9_gram102_run0_eq : (box11439_9_gram100_right.bind (run row11439Orientation.signs 1 0x7053)) = box11439_9_gram102_run0 := by decide +kernel

private theorem box11439_9_gram102_run : box11439_9_gram100_right.bind (run row11439Orientation.signs 1 0x7053) = box11439_9_gram102_run0 :=
  box11439_9_gram102_run0_eq

private def box11439_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram102_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box11439_9_gram102_left : Option (Grid 12) := box11439_9_gram102_leftRows.map Grid.ofRows
private theorem box11439_9_gram102_left_eq : splitChild? row11439Orientation.signs box11439_9_gram102_run0 0 0 3 10 (-92379220116637) false = box11439_9_gram102_left := by decide +kernel

private def box11439_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram102_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box11439_9_gram102_right : Option (Grid 12) := box11439_9_gram102_rightRows.map Grid.ofRows
private theorem box11439_9_gram102_right_eq : splitChild? row11439Orientation.signs box11439_9_gram102_run0 0 0 3 10 (-92379220116637) true = box11439_9_gram102_right := by decide +kernel

private def box11439_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram102_left.bind (run row11439Orientation.signs 15 0x21a5a253a15251323241a130213032a5a183a0528170a27676a5a073a753))).map Grid.toRows)
private def box11439_9_gram103_run0 : Option (Grid 12) := box11439_9_gram103_run0Rows.map Grid.ofRows
private theorem box11439_9_gram103_run0_eq : (box11439_9_gram102_left.bind (run row11439Orientation.signs 15 0x21a5a253a15251323241a130213032a5a183a0528170a27676a5a073a753)) = box11439_9_gram103_run0 := by decide +kernel

private theorem box11439_9_gram103_run : box11439_9_gram102_left.bind (run row11439Orientation.signs 15 0x21a5a253a15251323241a130213032a5a183a0528170a27676a5a073a753) = box11439_9_gram103_run0 :=
  box11439_9_gram103_run0_eq

def box11439_9_gram103 : Tree 12 := .close 15 0x21a5a253a15251323241a130213032a5a183a0528170a27676a5a073a753
private theorem box11439_9_gram103_checked : box11439_9_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram103_run (by decide +kernel)

private def box11439_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram102_right.bind (run row11439Orientation.signs 18 0x3241403142502130431032414031425021304310405232412130425332a5a27676a5a753))).map Grid.toRows)
private def box11439_9_gram104_run0 : Option (Grid 12) := box11439_9_gram104_run0Rows.map Grid.ofRows
private theorem box11439_9_gram104_run0_eq : (box11439_9_gram102_right.bind (run row11439Orientation.signs 18 0x3241403142502130431032414031425021304310405232412130425332a5a27676a5a753)) = box11439_9_gram104_run0 := by decide +kernel

private theorem box11439_9_gram104_run : box11439_9_gram102_right.bind (run row11439Orientation.signs 18 0x3241403142502130431032414031425021304310405232412130425332a5a27676a5a753) = box11439_9_gram104_run0 :=
  box11439_9_gram104_run0_eq

private def box11439_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram104_run0 0 0 0 5 (135942117307276) false).map Grid.toRows)
private def box11439_9_gram104_left : Option (Grid 12) := box11439_9_gram104_leftRows.map Grid.ofRows
private theorem box11439_9_gram104_left_eq : splitChild? row11439Orientation.signs box11439_9_gram104_run0 0 0 0 5 (135942117307276) false = box11439_9_gram104_left := by decide +kernel

private def box11439_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram104_run0 0 0 0 5 (135942117307276) true).map Grid.toRows)
private def box11439_9_gram104_right : Option (Grid 12) := box11439_9_gram104_rightRows.map Grid.ofRows
private theorem box11439_9_gram104_right_eq : splitChild? row11439Orientation.signs box11439_9_gram104_run0 0 0 0 5 (135942117307276) true = box11439_9_gram104_right := by decide +kernel

private def box11439_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram104_left.bind (run row11439Orientation.signs 9 0x321032a5a243324143214250215051302130))).map Grid.toRows)
private def box11439_9_gram105_run0 : Option (Grid 12) := box11439_9_gram105_run0Rows.map Grid.ofRows
private theorem box11439_9_gram105_run0_eq : (box11439_9_gram104_left.bind (run row11439Orientation.signs 9 0x321032a5a243324143214250215051302130)) = box11439_9_gram105_run0 := by decide +kernel

private theorem box11439_9_gram105_run : box11439_9_gram104_left.bind (run row11439Orientation.signs 9 0x321032a5a243324143214250215051302130) = box11439_9_gram105_run0 :=
  box11439_9_gram105_run0_eq

def box11439_9_gram105 : Tree 12 := .close 9 0x321032a5a243324143214250215051302130
private theorem box11439_9_gram105_checked : box11439_9_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram105_run (by decide +kernel)

private def box11439_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram104_right.bind (run row11439Orientation.signs 11 0x4230432032a5a253a243405232414031432142502130))).map Grid.toRows)
private def box11439_9_gram106_run0 : Option (Grid 12) := box11439_9_gram106_run0Rows.map Grid.ofRows
private theorem box11439_9_gram106_run0_eq : (box11439_9_gram104_right.bind (run row11439Orientation.signs 11 0x4230432032a5a253a243405232414031432142502130)) = box11439_9_gram106_run0 := by decide +kernel

private theorem box11439_9_gram106_run : box11439_9_gram104_right.bind (run row11439Orientation.signs 11 0x4230432032a5a253a243405232414031432142502130) = box11439_9_gram106_run0 :=
  box11439_9_gram106_run0_eq

def box11439_9_gram106 : Tree 12 := .close 11 0x4230432032a5a253a243405232414031432142502130
private theorem box11439_9_gram106_checked : box11439_9_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram106_run (by decide +kernel)

def box11439_9_gram104 : Tree 12 := .split 18 0x3241403142502130431032414031425021304310405232412130425332a5a27676a5a753 0 5 (135942117307276) box11439_9_gram105 box11439_9_gram106
private theorem box11439_9_gram104_checked : box11439_9_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram102_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram104_run box11439_9_gram104_left_eq box11439_9_gram104_right_eq box11439_9_gram105_checked box11439_9_gram106_checked

def box11439_9_gram102 : Tree 12 := .split 1 0x7053 3 10 (-92379220116637) box11439_9_gram103 box11439_9_gram104
private theorem box11439_9_gram102_checked : box11439_9_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram100_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram102_run box11439_9_gram102_left_eq box11439_9_gram102_right_eq box11439_9_gram103_checked box11439_9_gram104_checked

def box11439_9_gram100 : Tree 12 := .split 4 0x4031435040314350 3 5 (-46338011280155) box11439_9_gram101 box11439_9_gram102
private theorem box11439_9_gram100_checked : box11439_9_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram100_run box11439_9_gram100_left_eq box11439_9_gram100_right_eq box11439_9_gram101_checked box11439_9_gram102_checked

private def box11439_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram99_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_9_gram107_run0 : Option (Grid 12) := box11439_9_gram107_run0Rows.map Grid.ofRows
private theorem box11439_9_gram107_run0_eq : (box11439_9_gram99_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_9_gram107_run0 := by decide +kernel

private theorem box11439_9_gram107_run : box11439_9_gram99_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_9_gram107_run0 :=
  box11439_9_gram107_run0_eq

def box11439_9_gram107 : Tree 12 := .close 2 0x30414053
private theorem box11439_9_gram107_checked : box11439_9_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram107_run (by decide +kernel)

def box11439_9_gram99 : Tree 12 := .split 0 0x0 0 5 (158467059396349) box11439_9_gram100 box11439_9_gram107
private theorem box11439_9_gram99_checked : box11439_9_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram99_run box11439_9_gram99_left_eq box11439_9_gram99_right_eq box11439_9_gram100_checked box11439_9_gram107_checked

private def box11439_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5))).map Grid.toRows)
private def box11439_9_gram108_run0 : Option (Grid 12) := box11439_9_gram108_run0Rows.map Grid.ofRows
private theorem box11439_9_gram108_run0_eq : (box11439_9_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5)) = box11439_9_gram108_run0 := by decide +kernel

private theorem box11439_9_gram108_run : box11439_9_gram98_right.bind (run row11439Orientation.signs 2 0x403143a5) = box11439_9_gram108_run0 :=
  box11439_9_gram108_run0_eq

private def box11439_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram108_run0 0 0 0 5 (158467059396349) false).map Grid.toRows)
private def box11439_9_gram108_left : Option (Grid 12) := box11439_9_gram108_leftRows.map Grid.ofRows
private theorem box11439_9_gram108_left_eq : splitChild? row11439Orientation.signs box11439_9_gram108_run0 0 0 0 5 (158467059396349) false = box11439_9_gram108_left := by decide +kernel

private def box11439_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram108_run0 0 0 0 5 (158467059396349) true).map Grid.toRows)
private def box11439_9_gram108_right : Option (Grid 12) := box11439_9_gram108_rightRows.map Grid.ofRows
private theorem box11439_9_gram108_right_eq : splitChild? row11439Orientation.signs box11439_9_gram108_run0 0 0 0 5 (158467059396349) true = box11439_9_gram108_right := by decide +kernel

private def box11439_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram108_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_9_gram109_run0 : Option (Grid 12) := box11439_9_gram109_run0Rows.map Grid.ofRows
private theorem box11439_9_gram109_run0_eq : (box11439_9_gram108_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_9_gram109_run0 := by decide +kernel

private theorem box11439_9_gram109_run : box11439_9_gram108_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_9_gram109_run0 :=
  box11439_9_gram109_run0_eq

private def box11439_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram109_run0 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram109_left : Option (Grid 12) := box11439_9_gram109_leftRows.map Grid.ofRows
private theorem box11439_9_gram109_left_eq : splitChild? row11439Orientation.signs box11439_9_gram109_run0 0 0 3 5 (-46338011280155) false = box11439_9_gram109_left := by decide +kernel

private def box11439_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram109_run0 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram109_right : Option (Grid 12) := box11439_9_gram109_rightRows.map Grid.ofRows
private theorem box11439_9_gram109_right_eq : splitChild? row11439Orientation.signs box11439_9_gram109_run0 0 0 3 5 (-46338011280155) true = box11439_9_gram109_right := by decide +kernel

private def box11439_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram109_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350))).map Grid.toRows)
private def box11439_9_gram110_run0 : Option (Grid 12) := box11439_9_gram110_run0Rows.map Grid.ofRows
private theorem box11439_9_gram110_run0_eq : (box11439_9_gram109_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350)) = box11439_9_gram110_run0 := by decide +kernel

private theorem box11439_9_gram110_run : box11439_9_gram109_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350) = box11439_9_gram110_run0 :=
  box11439_9_gram110_run0_eq

def box11439_9_gram110 : Tree 12 := .close 12 0xa432324142502130431032a5a275a7534253405340314350
private theorem box11439_9_gram110_checked : box11439_9_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram110_run (by decide +kernel)

private def box11439_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram109_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_9_gram111_run0 : Option (Grid 12) := box11439_9_gram111_run0Rows.map Grid.ofRows
private theorem box11439_9_gram111_run0_eq : (box11439_9_gram109_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_9_gram111_run0 := by decide +kernel

private theorem box11439_9_gram111_run : box11439_9_gram109_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_9_gram111_run0 :=
  box11439_9_gram111_run0_eq

private def box11439_9_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram111_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box11439_9_gram111_left : Option (Grid 12) := box11439_9_gram111_leftRows.map Grid.ofRows
private theorem box11439_9_gram111_left_eq : splitChild? row11439Orientation.signs box11439_9_gram111_run0 0 0 3 10 (-46338011280155) false = box11439_9_gram111_left := by decide +kernel

private def box11439_9_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram111_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box11439_9_gram111_right : Option (Grid 12) := box11439_9_gram111_rightRows.map Grid.ofRows
private theorem box11439_9_gram111_right_eq : splitChild? row11439Orientation.signs box11439_9_gram111_run0 0 0 3 10 (-46338011280155) true = box11439_9_gram111_right := by decide +kernel

private theorem box11439_9_gram112_run : box11439_9_gram111_left.bind (run row11439Orientation.signs 0 0x0) = box11439_9_gram111_left :=
  run_from_zero row11439Orientation.signs 0 box11439_9_gram111_left

private def box11439_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram111_left 0 0 0 5 (135942117307276) false).map Grid.toRows)
private def box11439_9_gram112_left : Option (Grid 12) := box11439_9_gram112_leftRows.map Grid.ofRows
private theorem box11439_9_gram112_left_eq : splitChild? row11439Orientation.signs box11439_9_gram111_left 0 0 0 5 (135942117307276) false = box11439_9_gram112_left := by decide +kernel

private def box11439_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_9_gram111_left 0 0 0 5 (135942117307276) true).map Grid.toRows)
private def box11439_9_gram112_right : Option (Grid 12) := box11439_9_gram112_rightRows.map Grid.ofRows
private theorem box11439_9_gram112_right_eq : splitChild? row11439Orientation.signs box11439_9_gram111_left 0 0 0 5 (135942117307276) true = box11439_9_gram112_right := by decide +kernel

private def box11439_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram112_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130))).map Grid.toRows)
private def box11439_9_gram113_run0 : Option (Grid 12) := box11439_9_gram113_run0Rows.map Grid.ofRows
private theorem box11439_9_gram113_run0_eq : (box11439_9_gram112_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130)) = box11439_9_gram113_run0 := by decide +kernel

private theorem box11439_9_gram113_run : box11439_9_gram112_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130) = box11439_9_gram113_run0 :=
  box11439_9_gram113_run0_eq

def box11439_9_gram113 : Tree 12 := .close 6 0xa253a2433250321021505130
private theorem box11439_9_gram113_checked : box11439_9_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram112_left = true :=
  Tree.checkToFrom_close_eq box11439_9_gram113_run (by decide +kernel)

private def box11439_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250))).map Grid.toRows)
private def box11439_9_gram114_run0 : Option (Grid 12) := box11439_9_gram114_run0Rows.map Grid.ofRows
private theorem box11439_9_gram114_run0_eq : (box11439_9_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250)) = box11439_9_gram114_run0 := by decide +kernel

private theorem box11439_9_gram114_run : box11439_9_gram112_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250) = box11439_9_gram114_run0 :=
  box11439_9_gram114_run0_eq

def box11439_9_gram114 : Tree 12 := .close 6 0x3241213032a5a24343504250
private theorem box11439_9_gram114_checked : box11439_9_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram114_run (by decide +kernel)

def box11439_9_gram112 : Tree 12 := .split 0 0x0 0 5 (135942117307276) box11439_9_gram113 box11439_9_gram114
private theorem box11439_9_gram112_checked : box11439_9_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram111_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram112_run box11439_9_gram112_left_eq box11439_9_gram112_right_eq box11439_9_gram113_checked box11439_9_gram114_checked

private def box11439_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5))).map Grid.toRows)
private def box11439_9_gram115_run0 : Option (Grid 12) := box11439_9_gram115_run0Rows.map Grid.ofRows
private theorem box11439_9_gram115_run0_eq : (box11439_9_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5)) = box11439_9_gram115_run0 := by decide +kernel

private theorem box11439_9_gram115_run : box11439_9_gram111_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5) = box11439_9_gram115_run0 :=
  box11439_9_gram115_run0_eq

def box11439_9_gram115 : Tree 12 := .close 5 0x3241213032a5a24343a5
private theorem box11439_9_gram115_checked : box11439_9_gram115.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram111_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram115_run (by decide +kernel)

def box11439_9_gram111 : Tree 12 := .split 2 0x32707053 3 10 (-46338011280155) box11439_9_gram112 box11439_9_gram115
private theorem box11439_9_gram111_checked : box11439_9_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram109_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram111_run box11439_9_gram111_left_eq box11439_9_gram111_right_eq box11439_9_gram112_checked box11439_9_gram115_checked

def box11439_9_gram109 : Tree 12 := .split 1 0x4250 3 5 (-46338011280155) box11439_9_gram110 box11439_9_gram111
private theorem box11439_9_gram109_checked : box11439_9_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram108_left = true :=
  Tree.checkToFrom_split_eq box11439_9_gram109_run box11439_9_gram109_left_eq box11439_9_gram109_right_eq box11439_9_gram110_checked box11439_9_gram111_checked

private def box11439_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_9_gram108_right.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_9_gram116_run0 : Option (Grid 12) := box11439_9_gram116_run0Rows.map Grid.ofRows
private theorem box11439_9_gram116_run0_eq : (box11439_9_gram108_right.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_9_gram116_run0 := by decide +kernel

private theorem box11439_9_gram116_run : box11439_9_gram108_right.bind (run row11439Orientation.signs 2 0x30414053) = box11439_9_gram116_run0 :=
  box11439_9_gram116_run0_eq

def box11439_9_gram116 : Tree 12 := .close 2 0x30414053
private theorem box11439_9_gram116_checked : box11439_9_gram116.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram108_right = true :=
  Tree.checkToFrom_close_eq box11439_9_gram116_run (by decide +kernel)

def box11439_9_gram108 : Tree 12 := .split 2 0x403143a5 0 5 (158467059396349) box11439_9_gram109 box11439_9_gram116
private theorem box11439_9_gram108_checked : box11439_9_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram108_run box11439_9_gram108_left_eq box11439_9_gram108_right_eq box11439_9_gram109_checked box11439_9_gram116_checked

def box11439_9_gram98 : Tree 12 := .split 2 0x32707053 3 10 (-69358615698396) box11439_9_gram99 box11439_9_gram108
private theorem box11439_9_gram98_checked : box11439_9_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram96_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram98_run box11439_9_gram98_left_eq box11439_9_gram98_right_eq box11439_9_gram99_checked box11439_9_gram108_checked

def box11439_9_gram96 : Tree 12 := .split 0 0x0 3 5 (-69358615698396) box11439_9_gram97 box11439_9_gram98
private theorem box11439_9_gram96_checked : box11439_9_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram96_run box11439_9_gram96_left_eq box11439_9_gram96_right_eq box11439_9_gram97_checked box11439_9_gram98_checked

def box11439_9_gram70 : Tree 12 := .split 0 0x0 0 5 (113417175218204) box11439_9_gram71 box11439_9_gram96
theorem box11439_9_gram70_checked : box11439_9_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_9_gram70_run box11439_9_gram70_left_eq box11439_9_gram70_right_eq box11439_9_gram71_checked box11439_9_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
