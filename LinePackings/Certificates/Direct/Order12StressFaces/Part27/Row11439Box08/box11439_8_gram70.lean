module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

/-! # Gram checks for row 11439 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_8_gram70_run : box11439_8_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram4_right

private def box11439_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram4_right 0 0 0 5 (113305408813951) false).map Grid.toRows)
private def box11439_8_gram70_left : Option (Grid 12) := box11439_8_gram70_leftRows.map Grid.ofRows
private theorem box11439_8_gram70_left_eq : splitChild? row11439Orientation.signs box11439_8_gram4_right 0 0 0 5 (113305408813951) false = box11439_8_gram70_left := by decide +kernel

private def box11439_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram4_right 0 0 0 5 (113305408813951) true).map Grid.toRows)
private def box11439_8_gram70_right : Option (Grid 12) := box11439_8_gram70_rightRows.map Grid.ofRows
private theorem box11439_8_gram70_right_eq : splitChild? row11439Orientation.signs box11439_8_gram4_right 0 0 0 5 (113305408813951) true = box11439_8_gram70_right := by decide +kernel

private theorem box11439_8_gram71_run : box11439_8_gram70_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram70_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram70_left

private def box11439_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram70_left 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram71_left : Option (Grid 12) := box11439_8_gram71_leftRows.map Grid.ofRows
private theorem box11439_8_gram71_left_eq : splitChild? row11439Orientation.signs box11439_8_gram70_left 0 0 3 5 (-68451477373796) false = box11439_8_gram71_left := by decide +kernel

private def box11439_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram70_left 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram71_right : Option (Grid 12) := box11439_8_gram71_rightRows.map Grid.ofRows
private theorem box11439_8_gram71_right_eq : splitChild? row11439Orientation.signs box11439_8_gram70_left 0 0 3 5 (-68451477373796) true = box11439_8_gram71_right := by decide +kernel

private theorem box11439_8_gram72_run : box11439_8_gram71_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram71_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram71_left

private def box11439_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram71_left 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram72_left : Option (Grid 12) := box11439_8_gram72_leftRows.map Grid.ofRows
private theorem box11439_8_gram72_left_eq : splitChild? row11439Orientation.signs box11439_8_gram71_left 0 0 3 10 (-68451477373796) false = box11439_8_gram72_left := by decide +kernel

private def box11439_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram71_left 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram72_right : Option (Grid 12) := box11439_8_gram72_rightRows.map Grid.ofRows
private theorem box11439_8_gram72_right_eq : splitChild? row11439Orientation.signs box11439_8_gram71_left 0 0 3 10 (-68451477373796) true = box11439_8_gram72_right := by decide +kernel

private def box11439_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram72_left.bind (run row11439Orientation.signs 3 0xa27585a3a753))).map Grid.toRows)
private def box11439_8_gram73_run0 : Option (Grid 12) := box11439_8_gram73_run0Rows.map Grid.ofRows
private theorem box11439_8_gram73_run0_eq : (box11439_8_gram72_left.bind (run row11439Orientation.signs 3 0xa27585a3a753)) = box11439_8_gram73_run0 := by decide +kernel

private theorem box11439_8_gram73_run : box11439_8_gram72_left.bind (run row11439Orientation.signs 3 0xa27585a3a753) = box11439_8_gram73_run0 :=
  box11439_8_gram73_run0_eq

private def box11439_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram73_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram73_left : Option (Grid 12) := box11439_8_gram73_leftRows.map Grid.ofRows
private theorem box11439_8_gram73_left_eq : splitChild? row11439Orientation.signs box11439_8_gram73_run0 0 0 0 5 (67768221606021) false = box11439_8_gram73_left := by decide +kernel

private def box11439_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram73_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram73_right : Option (Grid 12) := box11439_8_gram73_rightRows.map Grid.ofRows
private theorem box11439_8_gram73_right_eq : splitChild? row11439Orientation.signs box11439_8_gram73_run0 0 0 0 5 (67768221606021) true = box11439_8_gram73_right := by decide +kernel

private def box11439_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram73_left.bind (run row11439Orientation.signs 14 0x312032a5a352a2713210a183a1528150213051203210213032102150))).map Grid.toRows)
private def box11439_8_gram74_run0 : Option (Grid 12) := box11439_8_gram74_run0Rows.map Grid.ofRows
private theorem box11439_8_gram74_run0_eq : (box11439_8_gram73_left.bind (run row11439Orientation.signs 14 0x312032a5a352a2713210a183a1528150213051203210213032102150)) = box11439_8_gram74_run0 := by decide +kernel

private theorem box11439_8_gram74_run : box11439_8_gram73_left.bind (run row11439Orientation.signs 14 0x312032a5a352a2713210a183a1528150213051203210213032102150) = box11439_8_gram74_run0 :=
  box11439_8_gram74_run0_eq

def box11439_8_gram74 : Tree 12 := .close 14 0x312032a5a352a2713210a183a1528150213051203210213032102150
private theorem box11439_8_gram74_checked : box11439_8_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram73_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram74_run (by decide +kernel)

private theorem box11439_8_gram75_run : box11439_8_gram73_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram73_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram73_right

private def box11439_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram73_right 0 0 3 5 (-91561698861648) false).map Grid.toRows)
private def box11439_8_gram75_left : Option (Grid 12) := box11439_8_gram75_leftRows.map Grid.ofRows
private theorem box11439_8_gram75_left_eq : splitChild? row11439Orientation.signs box11439_8_gram73_right 0 0 3 5 (-91561698861648) false = box11439_8_gram75_left := by decide +kernel

private def box11439_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram73_right 0 0 3 5 (-91561698861648) true).map Grid.toRows)
private def box11439_8_gram75_right : Option (Grid 12) := box11439_8_gram75_rightRows.map Grid.ofRows
private theorem box11439_8_gram75_right_eq : splitChild? row11439Orientation.signs box11439_8_gram73_right 0 0 3 5 (-91561698861648) true = box11439_8_gram75_right := by decide +kernel

private def box11439_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram75_left.bind (run row11439Orientation.signs 20 0x10a3a183a1728172a152a052a2718230213082a532a5a275a075a154a1838173a753875385305130))).map Grid.toRows)
private def box11439_8_gram76_run0 : Option (Grid 12) := box11439_8_gram76_run0Rows.map Grid.ofRows
private theorem box11439_8_gram76_run0_eq : (box11439_8_gram75_left.bind (run row11439Orientation.signs 20 0x10a3a183a1728172a152a052a2718230213082a532a5a275a075a154a1838173a753875385305130)) = box11439_8_gram76_run0 := by decide +kernel

private theorem box11439_8_gram76_run : box11439_8_gram75_left.bind (run row11439Orientation.signs 20 0x10a3a183a1728172a152a052a2718230213082a532a5a275a075a154a1838173a753875385305130) = box11439_8_gram76_run0 :=
  box11439_8_gram76_run0_eq

def box11439_8_gram76 : Tree 12 := .close 20 0x10a3a183a1728172a152a052a2718230213082a532a5a275a075a154a1838173a753875385305130
private theorem box11439_8_gram76_checked : box11439_8_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram76_run (by decide +kernel)

private def box11439_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram75_right.bind (run row11439Orientation.signs 32 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a0738073875385a0a7803270817070a57083a0738073875385a0a7807083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053))).map Grid.toRows)
private def box11439_8_gram77_run0 : Option (Grid 12) := box11439_8_gram77_run0Rows.map Grid.ofRows
private theorem box11439_8_gram77_run0_eq : (box11439_8_gram75_right.bind (run row11439Orientation.signs 32 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a0738073875385a0a7803270817070a57083a0738073875385a0a7807083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053)) = box11439_8_gram77_run0 := by decide +kernel

private def box11439_8_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram77_run0.bind (run row11439Orientation.signs 16 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a073))).map Grid.toRows)
private def box11439_8_gram77_run32 : Option (Grid 12) := box11439_8_gram77_run32Rows.map Grid.ofRows
private theorem box11439_8_gram77_run32_eq : (box11439_8_gram77_run0.bind (run row11439Orientation.signs 16 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a073)) = box11439_8_gram77_run32 := by decide +kernel

private theorem box11439_8_gram77_run : box11439_8_gram75_right.bind (run row11439Orientation.signs 48 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a0738073875385a0a7803270817070a57083a0738073875385a0a7807083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053) = box11439_8_gram77_run32 :=
  run_from_eq row11439Orientation.signs 32 16 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a0738073875385a0a7803270817070a57083a0738073875385a0a7807083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053 box11439_8_gram77_run0_eq (box11439_8_gram77_run32_eq)

def box11439_8_gram77 : Tree 12 := .close 48 0xa180a1708170a13070a3a183a052a271a780a1808170213070a5a1837083a0738073875385a0a7803270817070a57083a0738073875385a0a7807083a073875385a07083a073875385a070a57083a0738753a052a27585a37083a75387537053
private theorem box11439_8_gram77_checked : box11439_8_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram77_run (by decide +kernel)

def box11439_8_gram75 : Tree 12 := .split 0 0x0 3 5 (-91561698861648) box11439_8_gram76 box11439_8_gram77
private theorem box11439_8_gram75_checked : box11439_8_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram75_run box11439_8_gram75_left_eq box11439_8_gram75_right_eq box11439_8_gram76_checked box11439_8_gram77_checked

def box11439_8_gram73 : Tree 12 := .split 3 0xa27585a3a753 0 5 (67768221606021) box11439_8_gram74 box11439_8_gram75
private theorem box11439_8_gram73_checked : box11439_8_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram73_run box11439_8_gram73_left_eq box11439_8_gram73_right_eq box11439_8_gram74_checked box11439_8_gram75_checked

private def box11439_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753))).map Grid.toRows)
private def box11439_8_gram78_run0 : Option (Grid 12) := box11439_8_gram78_run0Rows.map Grid.ofRows
private theorem box11439_8_gram78_run0_eq : (box11439_8_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753)) = box11439_8_gram78_run0 := by decide +kernel

private theorem box11439_8_gram78_run : box11439_8_gram72_right.bind (run row11439Orientation.signs 6 0xa043403143a5a275a083a753) = box11439_8_gram78_run0 :=
  box11439_8_gram78_run0_eq

private def box11439_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram78_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram78_left : Option (Grid 12) := box11439_8_gram78_leftRows.map Grid.ofRows
private theorem box11439_8_gram78_left_eq : splitChild? row11439Orientation.signs box11439_8_gram78_run0 0 0 0 5 (67768221606021) false = box11439_8_gram78_left := by decide +kernel

private def box11439_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram78_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram78_right : Option (Grid 12) := box11439_8_gram78_rightRows.map Grid.ofRows
private theorem box11439_8_gram78_right_eq : splitChild? row11439Orientation.signs box11439_8_gram78_run0 0 0 0 5 (67768221606021) true = box11439_8_gram78_right := by decide +kernel

private def box11439_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150))).map Grid.toRows)
private def box11439_8_gram79_run0 : Option (Grid 12) := box11439_8_gram79_run0Rows.map Grid.ofRows
private theorem box11439_8_gram79_run0_eq : (box11439_8_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150)) = box11439_8_gram79_run0 := by decide +kernel

private theorem box11439_8_gram79_run : box11439_8_gram78_left.bind (run row11439Orientation.signs 5 0x312032a5a24332102150) = box11439_8_gram79_run0 :=
  box11439_8_gram79_run0_eq

def box11439_8_gram79 : Tree 12 := .close 5 0x312032a5a24332102150
private theorem box11439_8_gram79_checked : box11439_8_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram79_run (by decide +kernel)

private def box11439_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052))).map Grid.toRows)
private def box11439_8_gram80_run0 : Option (Grid 12) := box11439_8_gram80_run0Rows.map Grid.ofRows
private theorem box11439_8_gram80_run0_eq : (box11439_8_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052)) = box11439_8_gram80_run0 := by decide +kernel

private theorem box11439_8_gram80_run : box11439_8_gram78_right.bind (run row11439Orientation.signs 2 0x40a3a052) = box11439_8_gram80_run0 :=
  box11439_8_gram80_run0_eq

def box11439_8_gram80 : Tree 12 := .close 2 0x40a3a052
private theorem box11439_8_gram80_checked : box11439_8_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram80_run (by decide +kernel)

def box11439_8_gram78 : Tree 12 := .split 6 0xa043403143a5a275a083a753 0 5 (67768221606021) box11439_8_gram79 box11439_8_gram80
private theorem box11439_8_gram78_checked : box11439_8_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram72_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram78_run box11439_8_gram78_left_eq box11439_8_gram78_right_eq box11439_8_gram79_checked box11439_8_gram80_checked

def box11439_8_gram72 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box11439_8_gram73 box11439_8_gram78
private theorem box11439_8_gram72_checked : box11439_8_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram72_run box11439_8_gram72_left_eq box11439_8_gram72_right_eq box11439_8_gram73_checked box11439_8_gram78_checked

private theorem box11439_8_gram81_run : box11439_8_gram71_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram71_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram71_right

private def box11439_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram71_right 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram81_left : Option (Grid 12) := box11439_8_gram81_leftRows.map Grid.ofRows
private theorem box11439_8_gram81_left_eq : splitChild? row11439Orientation.signs box11439_8_gram71_right 0 0 3 10 (-68451477373796) false = box11439_8_gram81_left := by decide +kernel

private def box11439_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram71_right 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram81_right : Option (Grid 12) := box11439_8_gram81_rightRows.map Grid.ofRows
private theorem box11439_8_gram81_right_eq : splitChild? row11439Orientation.signs box11439_8_gram71_right 0 0 3 10 (-68451477373796) true = box11439_8_gram81_right := by decide +kernel

private theorem box11439_8_gram82_run : box11439_8_gram81_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram81_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram81_left

private def box11439_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram81_left 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram82_left : Option (Grid 12) := box11439_8_gram82_leftRows.map Grid.ofRows
private theorem box11439_8_gram82_left_eq : splitChild? row11439Orientation.signs box11439_8_gram81_left 0 0 0 5 (67768221606021) false = box11439_8_gram82_left := by decide +kernel

private def box11439_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram81_left 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram82_right : Option (Grid 12) := box11439_8_gram82_rightRows.map Grid.ofRows
private theorem box11439_8_gram82_right_eq : splitChild? row11439Orientation.signs box11439_8_gram81_left 0 0 0 5 (67768221606021) true = box11439_8_gram82_right := by decide +kernel

private def box11439_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_8_gram83_run0 : Option (Grid 12) := box11439_8_gram83_run0Rows.map Grid.ofRows
private theorem box11439_8_gram83_run0_eq : (box11439_8_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_8_gram83_run0 := by decide +kernel

private theorem box11439_8_gram83_run : box11439_8_gram82_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_8_gram83_run0 :=
  box11439_8_gram83_run0_eq

def box11439_8_gram83 : Tree 12 := .close 3 0x312021505130
private theorem box11439_8_gram83_checked : box11439_8_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram83_run (by decide +kernel)

private def box11439_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram82_right.bind (run row11439Orientation.signs 10 0x3210213032108230213032102130321021505130))).map Grid.toRows)
private def box11439_8_gram84_run0 : Option (Grid 12) := box11439_8_gram84_run0Rows.map Grid.ofRows
private theorem box11439_8_gram84_run0_eq : (box11439_8_gram82_right.bind (run row11439Orientation.signs 10 0x3210213032108230213032102130321021505130)) = box11439_8_gram84_run0 := by decide +kernel

private theorem box11439_8_gram84_run : box11439_8_gram82_right.bind (run row11439Orientation.signs 10 0x3210213032108230213032102130321021505130) = box11439_8_gram84_run0 :=
  box11439_8_gram84_run0_eq

private def box11439_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram84_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram84_left : Option (Grid 12) := box11439_8_gram84_leftRows.map Grid.ofRows
private theorem box11439_8_gram84_left_eq : splitChild? row11439Orientation.signs box11439_8_gram84_run0 0 0 3 5 (-45341255885944) false = box11439_8_gram84_left := by decide +kernel

private def box11439_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram84_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram84_right : Option (Grid 12) := box11439_8_gram84_rightRows.map Grid.ofRows
private theorem box11439_8_gram84_right_eq : splitChild? row11439Orientation.signs box11439_8_gram84_run0 0 0 3 5 (-45341255885944) true = box11439_8_gram84_right := by decide +kernel

private def box11439_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram84_left.bind (run row11439Orientation.signs 4 0x7083875385a37053))).map Grid.toRows)
private def box11439_8_gram85_run0 : Option (Grid 12) := box11439_8_gram85_run0Rows.map Grid.ofRows
private theorem box11439_8_gram85_run0_eq : (box11439_8_gram84_left.bind (run row11439Orientation.signs 4 0x7083875385a37053)) = box11439_8_gram85_run0 := by decide +kernel

private theorem box11439_8_gram85_run : box11439_8_gram84_left.bind (run row11439Orientation.signs 4 0x7083875385a37053) = box11439_8_gram85_run0 :=
  box11439_8_gram85_run0_eq

private def box11439_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram85_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box11439_8_gram85_left : Option (Grid 12) := box11439_8_gram85_leftRows.map Grid.ofRows
private theorem box11439_8_gram85_left_eq : splitChild? row11439Orientation.signs box11439_8_gram85_run0 0 0 3 10 (-91561698861648) false = box11439_8_gram85_left := by decide +kernel

private def box11439_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram85_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box11439_8_gram85_right : Option (Grid 12) := box11439_8_gram85_rightRows.map Grid.ofRows
private theorem box11439_8_gram85_right_eq : splitChild? row11439Orientation.signs box11439_8_gram85_run0 0 0 3 10 (-91561698861648) true = box11439_8_gram85_right := by decide +kernel

private def box11439_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram85_left.bind (run row11439Orientation.signs 28 0x107371a2a172a1527032a271a7212150a13021305120321032a5a18351837083a27387538172a052213082a532a587a385a3a273a073a753))).map Grid.toRows)
private def box11439_8_gram86_run0 : Option (Grid 12) := box11439_8_gram86_run0Rows.map Grid.ofRows
private theorem box11439_8_gram86_run0_eq : (box11439_8_gram85_left.bind (run row11439Orientation.signs 28 0x107371a2a172a1527032a271a7212150a13021305120321032a5a18351837083a27387538172a052213082a532a587a385a3a273a073a753)) = box11439_8_gram86_run0 := by decide +kernel

private theorem box11439_8_gram86_run : box11439_8_gram85_left.bind (run row11439Orientation.signs 28 0x107371a2a172a1527032a271a7212150a13021305120321032a5a18351837083a27387538172a052213082a532a587a385a3a273a073a753) = box11439_8_gram86_run0 :=
  box11439_8_gram86_run0_eq

def box11439_8_gram86 : Tree 12 := .close 28 0x107371a2a172a1527032a271a7212150a13021305120321032a5a18351837083a27387538172a052213082a532a587a385a3a273a073a753
private theorem box11439_8_gram86_checked : box11439_8_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram86_run (by decide +kernel)

private def box11439_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram85_right.bind (run row11439Orientation.signs 6 0x3241213043a532a5a273a753))).map Grid.toRows)
private def box11439_8_gram87_run0 : Option (Grid 12) := box11439_8_gram87_run0Rows.map Grid.ofRows
private theorem box11439_8_gram87_run0_eq : (box11439_8_gram85_right.bind (run row11439Orientation.signs 6 0x3241213043a532a5a273a753)) = box11439_8_gram87_run0 := by decide +kernel

private theorem box11439_8_gram87_run : box11439_8_gram85_right.bind (run row11439Orientation.signs 6 0x3241213043a532a5a273a753) = box11439_8_gram87_run0 :=
  box11439_8_gram87_run0_eq

def box11439_8_gram87 : Tree 12 := .close 6 0x3241213043a532a5a273a753
private theorem box11439_8_gram87_checked : box11439_8_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram87_run (by decide +kernel)

def box11439_8_gram85 : Tree 12 := .split 4 0x7083875385a37053 3 10 (-91561698861648) box11439_8_gram86 box11439_8_gram87
private theorem box11439_8_gram85_checked : box11439_8_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram85_run box11439_8_gram85_left_eq box11439_8_gram85_right_eq box11439_8_gram86_checked box11439_8_gram87_checked

private def box11439_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130))).map Grid.toRows)
private def box11439_8_gram88_run0 : Option (Grid 12) := box11439_8_gram88_run0Rows.map Grid.ofRows
private theorem box11439_8_gram88_run0_eq : (box11439_8_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130)) = box11439_8_gram88_run0 := by decide +kernel

private theorem box11439_8_gram88_run : box11439_8_gram84_right.bind (run row11439Orientation.signs 7 0x312032a5a2733210a75321505130) = box11439_8_gram88_run0 :=
  box11439_8_gram88_run0_eq

def box11439_8_gram88 : Tree 12 := .close 7 0x312032a5a2733210a75321505130
private theorem box11439_8_gram88_checked : box11439_8_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram88_run (by decide +kernel)

def box11439_8_gram84 : Tree 12 := .split 10 0x3210213032108230213032102130321021505130 3 5 (-45341255885944) box11439_8_gram85 box11439_8_gram88
private theorem box11439_8_gram84_checked : box11439_8_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram84_run box11439_8_gram84_left_eq box11439_8_gram84_right_eq box11439_8_gram85_checked box11439_8_gram88_checked

def box11439_8_gram82 : Tree 12 := .split 0 0x0 0 5 (67768221606021) box11439_8_gram83 box11439_8_gram84
private theorem box11439_8_gram82_checked : box11439_8_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram82_run box11439_8_gram82_left_eq box11439_8_gram82_right_eq box11439_8_gram83_checked box11439_8_gram84_checked

private theorem box11439_8_gram89_run : box11439_8_gram81_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram81_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram81_right

private def box11439_8_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram81_right 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram89_left : Option (Grid 12) := box11439_8_gram89_leftRows.map Grid.ofRows
private theorem box11439_8_gram89_left_eq : splitChild? row11439Orientation.signs box11439_8_gram81_right 0 0 0 5 (67768221606021) false = box11439_8_gram89_left := by decide +kernel

private def box11439_8_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram81_right 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram89_right : Option (Grid 12) := box11439_8_gram89_rightRows.map Grid.ofRows
private theorem box11439_8_gram89_right_eq : splitChild? row11439Orientation.signs box11439_8_gram81_right 0 0 0 5 (67768221606021) true = box11439_8_gram89_right := by decide +kernel

private def box11439_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_8_gram90_run0 : Option (Grid 12) := box11439_8_gram90_run0Rows.map Grid.ofRows
private theorem box11439_8_gram90_run0_eq : (box11439_8_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_8_gram90_run0 := by decide +kernel

private theorem box11439_8_gram90_run : box11439_8_gram89_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_8_gram90_run0 :=
  box11439_8_gram90_run0_eq

def box11439_8_gram90 : Tree 12 := .close 3 0x312021505130
private theorem box11439_8_gram90_checked : box11439_8_gram90.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram89_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram90_run (by decide +kernel)

private def box11439_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram89_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130))).map Grid.toRows)
private def box11439_8_gram91_run0 : Option (Grid 12) := box11439_8_gram91_run0Rows.map Grid.ofRows
private theorem box11439_8_gram91_run0_eq : (box11439_8_gram89_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130)) = box11439_8_gram91_run0 := by decide +kernel

private theorem box11439_8_gram91_run : box11439_8_gram89_right.bind (run row11439Orientation.signs 7 0x3210213032102130321021505130) = box11439_8_gram91_run0 :=
  box11439_8_gram91_run0_eq

private def box11439_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram91_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram91_left : Option (Grid 12) := box11439_8_gram91_leftRows.map Grid.ofRows
private theorem box11439_8_gram91_left_eq : splitChild? row11439Orientation.signs box11439_8_gram91_run0 0 0 3 5 (-45341255885944) false = box11439_8_gram91_left := by decide +kernel

private def box11439_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram91_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram91_right : Option (Grid 12) := box11439_8_gram91_rightRows.map Grid.ofRows
private theorem box11439_8_gram91_right_eq : splitChild? row11439Orientation.signs box11439_8_gram91_run0 0 0 3 5 (-45341255885944) true = box11439_8_gram91_right := by decide +kernel

private def box11439_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753))).map Grid.toRows)
private def box11439_8_gram92_run0 : Option (Grid 12) := box11439_8_gram92_run0Rows.map Grid.ofRows
private theorem box11439_8_gram92_run0_eq : (box11439_8_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753)) = box11439_8_gram92_run0 := by decide +kernel

private theorem box11439_8_gram92_run : box11439_8_gram91_left.bind (run row11439Orientation.signs 4 0x312032a5a273a753) = box11439_8_gram92_run0 :=
  box11439_8_gram92_run0_eq

def box11439_8_gram92 : Tree 12 := .close 4 0x312032a5a273a753
private theorem box11439_8_gram92_checked : box11439_8_gram92.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram92_run (by decide +kernel)

private def box11439_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram91_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130))).map Grid.toRows)
private def box11439_8_gram93_run0 : Option (Grid 12) := box11439_8_gram93_run0Rows.map Grid.ofRows
private theorem box11439_8_gram93_run0_eq : (box11439_8_gram91_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130)) = box11439_8_gram93_run0 := by decide +kernel

private theorem box11439_8_gram93_run : box11439_8_gram91_right.bind (run row11439Orientation.signs 6 0xa273a2533210a75321505130) = box11439_8_gram93_run0 :=
  box11439_8_gram93_run0_eq

def box11439_8_gram93 : Tree 12 := .close 6 0xa273a2533210a75321505130
private theorem box11439_8_gram93_checked : box11439_8_gram93.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram93_run (by decide +kernel)

def box11439_8_gram91 : Tree 12 := .split 7 0x3210213032102130321021505130 3 5 (-45341255885944) box11439_8_gram92 box11439_8_gram93
private theorem box11439_8_gram91_checked : box11439_8_gram91.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram89_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram91_run box11439_8_gram91_left_eq box11439_8_gram91_right_eq box11439_8_gram92_checked box11439_8_gram93_checked

def box11439_8_gram89 : Tree 12 := .split 0 0x0 0 5 (67768221606021) box11439_8_gram90 box11439_8_gram91
private theorem box11439_8_gram89_checked : box11439_8_gram89.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram81_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram89_run box11439_8_gram89_left_eq box11439_8_gram89_right_eq box11439_8_gram90_checked box11439_8_gram91_checked

def box11439_8_gram81 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box11439_8_gram82 box11439_8_gram89
private theorem box11439_8_gram81_checked : box11439_8_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram81_run box11439_8_gram81_left_eq box11439_8_gram81_right_eq box11439_8_gram82_checked box11439_8_gram89_checked

def box11439_8_gram71 : Tree 12 := .split 0 0x0 3 5 (-68451477373796) box11439_8_gram72 box11439_8_gram81
private theorem box11439_8_gram71_checked : box11439_8_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram70_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram71_run box11439_8_gram71_left_eq box11439_8_gram71_right_eq box11439_8_gram72_checked box11439_8_gram81_checked

private def box11439_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram70_right.bind (run row11439Orientation.signs 1 0x3270))).map Grid.toRows)
private def box11439_8_gram94_run0 : Option (Grid 12) := box11439_8_gram94_run0Rows.map Grid.ofRows
private theorem box11439_8_gram94_run0_eq : (box11439_8_gram70_right.bind (run row11439Orientation.signs 1 0x3270)) = box11439_8_gram94_run0 := by decide +kernel

private theorem box11439_8_gram94_run : box11439_8_gram70_right.bind (run row11439Orientation.signs 1 0x3270) = box11439_8_gram94_run0 :=
  box11439_8_gram94_run0_eq

private def box11439_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram94_run0 0 0 3 5 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram94_left : Option (Grid 12) := box11439_8_gram94_leftRows.map Grid.ofRows
private theorem box11439_8_gram94_left_eq : splitChild? row11439Orientation.signs box11439_8_gram94_run0 0 0 3 5 (-68451477373796) false = box11439_8_gram94_left := by decide +kernel

private def box11439_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram94_run0 0 0 3 5 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram94_right : Option (Grid 12) := box11439_8_gram94_rightRows.map Grid.ofRows
private theorem box11439_8_gram94_right_eq : splitChild? row11439Orientation.signs box11439_8_gram94_run0 0 0 3 5 (-68451477373796) true = box11439_8_gram94_right := by decide +kernel

private def box11439_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram94_left.bind (run row11439Orientation.signs 15 0x20a5a243a0435043a052403142504310504340314310a053405340314350))).map Grid.toRows)
private def box11439_8_gram95_run0 : Option (Grid 12) := box11439_8_gram95_run0Rows.map Grid.ofRows
private theorem box11439_8_gram95_run0_eq : (box11439_8_gram94_left.bind (run row11439Orientation.signs 15 0x20a5a243a0435043a052403142504310504340314310a053405340314350)) = box11439_8_gram95_run0 := by decide +kernel

private theorem box11439_8_gram95_run : box11439_8_gram94_left.bind (run row11439Orientation.signs 15 0x20a5a243a0435043a052403142504310504340314310a053405340314350) = box11439_8_gram95_run0 :=
  box11439_8_gram95_run0_eq

def box11439_8_gram95 : Tree 12 := .close 15 0x20a5a243a0435043a052403142504310504340314310a053405340314350
private theorem box11439_8_gram95_checked : box11439_8_gram95.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram95_run (by decide +kernel)

private def box11439_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram94_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_8_gram96_run0 : Option (Grid 12) := box11439_8_gram96_run0Rows.map Grid.ofRows
private theorem box11439_8_gram96_run0_eq : (box11439_8_gram94_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_8_gram96_run0 := by decide +kernel

private theorem box11439_8_gram96_run : box11439_8_gram94_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_8_gram96_run0 :=
  box11439_8_gram96_run0_eq

private def box11439_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram96_run0 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box11439_8_gram96_left : Option (Grid 12) := box11439_8_gram96_leftRows.map Grid.ofRows
private theorem box11439_8_gram96_left_eq : splitChild? row11439Orientation.signs box11439_8_gram96_run0 0 0 3 10 (-68451477373796) false = box11439_8_gram96_left := by decide +kernel

private def box11439_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram96_run0 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box11439_8_gram96_right : Option (Grid 12) := box11439_8_gram96_rightRows.map Grid.ofRows
private theorem box11439_8_gram96_right_eq : splitChild? row11439Orientation.signs box11439_8_gram96_run0 0 0 3 10 (-68451477373796) true = box11439_8_gram96_right := by decide +kernel

private theorem box11439_8_gram97_run : box11439_8_gram96_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram96_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram96_left

private def box11439_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram96_left 0 0 0 5 (158842596021880) false).map Grid.toRows)
private def box11439_8_gram97_left : Option (Grid 12) := box11439_8_gram97_leftRows.map Grid.ofRows
private theorem box11439_8_gram97_left_eq : splitChild? row11439Orientation.signs box11439_8_gram96_left 0 0 0 5 (158842596021880) false = box11439_8_gram97_left := by decide +kernel

private def box11439_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram96_left 0 0 0 5 (158842596021880) true).map Grid.toRows)
private def box11439_8_gram97_right : Option (Grid 12) := box11439_8_gram97_rightRows.map Grid.ofRows
private theorem box11439_8_gram97_right_eq : splitChild? row11439Orientation.signs box11439_8_gram96_left 0 0 0 5 (158842596021880) true = box11439_8_gram97_right := by decide +kernel

private def box11439_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram97_left.bind (run row11439Orientation.signs 2 0x40314350))).map Grid.toRows)
private def box11439_8_gram98_run0 : Option (Grid 12) := box11439_8_gram98_run0Rows.map Grid.ofRows
private theorem box11439_8_gram98_run0_eq : (box11439_8_gram97_left.bind (run row11439Orientation.signs 2 0x40314350)) = box11439_8_gram98_run0 := by decide +kernel

private theorem box11439_8_gram98_run : box11439_8_gram97_left.bind (run row11439Orientation.signs 2 0x40314350) = box11439_8_gram98_run0 :=
  box11439_8_gram98_run0_eq

private def box11439_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram98_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram98_left : Option (Grid 12) := box11439_8_gram98_leftRows.map Grid.ofRows
private theorem box11439_8_gram98_left_eq : splitChild? row11439Orientation.signs box11439_8_gram98_run0 0 0 3 5 (-45341255885944) false = box11439_8_gram98_left := by decide +kernel

private def box11439_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram98_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram98_right : Option (Grid 12) := box11439_8_gram98_rightRows.map Grid.ofRows
private theorem box11439_8_gram98_right_eq : splitChild? row11439Orientation.signs box11439_8_gram98_run0 0 0 3 5 (-45341255885944) true = box11439_8_gram98_right := by decide +kernel

private def box11439_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram98_left.bind (run row11439Orientation.signs 20 0x4230432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350))).map Grid.toRows)
private def box11439_8_gram99_run0 : Option (Grid 12) := box11439_8_gram99_run0Rows.map Grid.ofRows
private theorem box11439_8_gram99_run0_eq : (box11439_8_gram98_left.bind (run row11439Orientation.signs 20 0x4230432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350)) = box11439_8_gram99_run0 := by decide +kernel

private theorem box11439_8_gram99_run : box11439_8_gram98_left.bind (run row11439Orientation.signs 20 0x4230432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350) = box11439_8_gram99_run0 :=
  box11439_8_gram99_run0_eq

def box11439_8_gram99 : Tree 12 := .close 20 0x4230432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350
private theorem box11439_8_gram99_checked : box11439_8_gram99.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram98_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram99_run (by decide +kernel)

private def box11439_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram98_right.bind (run row11439Orientation.signs 4 0x3270705343504250))).map Grid.toRows)
private def box11439_8_gram100_run0 : Option (Grid 12) := box11439_8_gram100_run0Rows.map Grid.ofRows
private theorem box11439_8_gram100_run0_eq : (box11439_8_gram98_right.bind (run row11439Orientation.signs 4 0x3270705343504250)) = box11439_8_gram100_run0 := by decide +kernel

private theorem box11439_8_gram100_run : box11439_8_gram98_right.bind (run row11439Orientation.signs 4 0x3270705343504250) = box11439_8_gram100_run0 :=
  box11439_8_gram100_run0_eq

private def box11439_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram100_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box11439_8_gram100_left : Option (Grid 12) := box11439_8_gram100_leftRows.map Grid.ofRows
private theorem box11439_8_gram100_left_eq : splitChild? row11439Orientation.signs box11439_8_gram100_run0 0 0 3 10 (-91561698861648) false = box11439_8_gram100_left := by decide +kernel

private def box11439_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram100_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box11439_8_gram100_right : Option (Grid 12) := box11439_8_gram100_rightRows.map Grid.ofRows
private theorem box11439_8_gram100_right_eq : splitChild? row11439Orientation.signs box11439_8_gram100_run0 0 0 3 10 (-91561698861648) true = box11439_8_gram100_right := by decide +kernel

private def box11439_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram100_left.bind (run row11439Orientation.signs 18 0x21a55183a253a15251323241a130213032a5a183a0528170a27676a587a385a3a073a753))).map Grid.toRows)
private def box11439_8_gram101_run0 : Option (Grid 12) := box11439_8_gram101_run0Rows.map Grid.ofRows
private theorem box11439_8_gram101_run0_eq : (box11439_8_gram100_left.bind (run row11439Orientation.signs 18 0x21a55183a253a15251323241a130213032a5a183a0528170a27676a587a385a3a073a753)) = box11439_8_gram101_run0 := by decide +kernel

private theorem box11439_8_gram101_run : box11439_8_gram100_left.bind (run row11439Orientation.signs 18 0x21a55183a253a15251323241a130213032a5a183a0528170a27676a587a385a3a073a753) = box11439_8_gram101_run0 :=
  box11439_8_gram101_run0_eq

def box11439_8_gram101 : Tree 12 := .close 18 0x21a55183a253a15251323241a130213032a5a183a0528170a27676a587a385a3a073a753
private theorem box11439_8_gram101_checked : box11439_8_gram101.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram100_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram101_run (by decide +kernel)

private theorem box11439_8_gram102_run : box11439_8_gram100_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram100_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram100_right

private def box11439_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram100_right 0 0 0 5 (136074002417915) false).map Grid.toRows)
private def box11439_8_gram102_left : Option (Grid 12) := box11439_8_gram102_leftRows.map Grid.ofRows
private theorem box11439_8_gram102_left_eq : splitChild? row11439Orientation.signs box11439_8_gram100_right 0 0 0 5 (136074002417915) false = box11439_8_gram102_left := by decide +kernel

private def box11439_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram100_right 0 0 0 5 (136074002417915) true).map Grid.toRows)
private def box11439_8_gram102_right : Option (Grid 12) := box11439_8_gram102_rightRows.map Grid.ofRows
private theorem box11439_8_gram102_right_eq : splitChild? row11439Orientation.signs box11439_8_gram100_right 0 0 0 5 (136074002417915) true = box11439_8_gram102_right := by decide +kernel

private def box11439_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130))).map Grid.toRows)
private def box11439_8_gram103_run0 : Option (Grid 12) := box11439_8_gram103_run0Rows.map Grid.ofRows
private theorem box11439_8_gram103_run0_eq : (box11439_8_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130)) = box11439_8_gram103_run0 := by decide +kernel

private theorem box11439_8_gram103_run : box11439_8_gram102_left.bind (run row11439Orientation.signs 8 0xa253a243435042503250321021505130) = box11439_8_gram103_run0 :=
  box11439_8_gram103_run0_eq

def box11439_8_gram103 : Tree 12 := .close 8 0xa253a243435042503250321021505130
private theorem box11439_8_gram103_checked : box11439_8_gram103.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram102_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram103_run (by decide +kernel)

private def box11439_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram102_right.bind (run row11439Orientation.signs 11 0x432032a5a24332414031217042504310705340534031))).map Grid.toRows)
private def box11439_8_gram104_run0 : Option (Grid 12) := box11439_8_gram104_run0Rows.map Grid.ofRows
private theorem box11439_8_gram104_run0_eq : (box11439_8_gram102_right.bind (run row11439Orientation.signs 11 0x432032a5a24332414031217042504310705340534031)) = box11439_8_gram104_run0 := by decide +kernel

private theorem box11439_8_gram104_run : box11439_8_gram102_right.bind (run row11439Orientation.signs 11 0x432032a5a24332414031217042504310705340534031) = box11439_8_gram104_run0 :=
  box11439_8_gram104_run0_eq

def box11439_8_gram104 : Tree 12 := .close 11 0x432032a5a24332414031217042504310705340534031
private theorem box11439_8_gram104_checked : box11439_8_gram104.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram102_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram104_run (by decide +kernel)

def box11439_8_gram102 : Tree 12 := .split 0 0x0 0 5 (136074002417915) box11439_8_gram103 box11439_8_gram104
private theorem box11439_8_gram102_checked : box11439_8_gram102.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram100_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram102_run box11439_8_gram102_left_eq box11439_8_gram102_right_eq box11439_8_gram103_checked box11439_8_gram104_checked

def box11439_8_gram100 : Tree 12 := .split 4 0x3270705343504250 3 10 (-91561698861648) box11439_8_gram101 box11439_8_gram102
private theorem box11439_8_gram100_checked : box11439_8_gram100.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram98_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram100_run box11439_8_gram100_left_eq box11439_8_gram100_right_eq box11439_8_gram101_checked box11439_8_gram102_checked

def box11439_8_gram98 : Tree 12 := .split 2 0x40314350 3 5 (-45341255885944) box11439_8_gram99 box11439_8_gram100
private theorem box11439_8_gram98_checked : box11439_8_gram98.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram97_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram98_run box11439_8_gram98_left_eq box11439_8_gram98_right_eq box11439_8_gram99_checked box11439_8_gram100_checked

private def box11439_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350))).map Grid.toRows)
private def box11439_8_gram105_run0 : Option (Grid 12) := box11439_8_gram105_run0Rows.map Grid.ofRows
private theorem box11439_8_gram105_run0_eq : (box11439_8_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350)) = box11439_8_gram105_run0 := by decide +kernel

private theorem box11439_8_gram105_run : box11439_8_gram97_right.bind (run row11439Orientation.signs 9 0x432032a5a243403142504310405340314350) = box11439_8_gram105_run0 :=
  box11439_8_gram105_run0_eq

def box11439_8_gram105 : Tree 12 := .close 9 0x432032a5a243403142504310405340314350
private theorem box11439_8_gram105_checked : box11439_8_gram105.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram97_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram105_run (by decide +kernel)

def box11439_8_gram97 : Tree 12 := .split 0 0x0 0 5 (158842596021880) box11439_8_gram98 box11439_8_gram105
private theorem box11439_8_gram97_checked : box11439_8_gram97.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram96_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram97_run box11439_8_gram97_left_eq box11439_8_gram97_right_eq box11439_8_gram98_checked box11439_8_gram105_checked

private def box11439_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5))).map Grid.toRows)
private def box11439_8_gram106_run0 : Option (Grid 12) := box11439_8_gram106_run0Rows.map Grid.ofRows
private theorem box11439_8_gram106_run0_eq : (box11439_8_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5)) = box11439_8_gram106_run0 := by decide +kernel

private theorem box11439_8_gram106_run : box11439_8_gram96_right.bind (run row11439Orientation.signs 2 0x403143a5) = box11439_8_gram106_run0 :=
  box11439_8_gram106_run0_eq

private def box11439_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram106_run0 0 0 0 5 (158842596021880) false).map Grid.toRows)
private def box11439_8_gram106_left : Option (Grid 12) := box11439_8_gram106_leftRows.map Grid.ofRows
private theorem box11439_8_gram106_left_eq : splitChild? row11439Orientation.signs box11439_8_gram106_run0 0 0 0 5 (158842596021880) false = box11439_8_gram106_left := by decide +kernel

private def box11439_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram106_run0 0 0 0 5 (158842596021880) true).map Grid.toRows)
private def box11439_8_gram106_right : Option (Grid 12) := box11439_8_gram106_rightRows.map Grid.ofRows
private theorem box11439_8_gram106_right_eq : splitChild? row11439Orientation.signs box11439_8_gram106_run0 0 0 0 5 (158842596021880) true = box11439_8_gram106_right := by decide +kernel

private def box11439_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram106_left.bind (run row11439Orientation.signs 1 0x4250))).map Grid.toRows)
private def box11439_8_gram107_run0 : Option (Grid 12) := box11439_8_gram107_run0Rows.map Grid.ofRows
private theorem box11439_8_gram107_run0_eq : (box11439_8_gram106_left.bind (run row11439Orientation.signs 1 0x4250)) = box11439_8_gram107_run0 := by decide +kernel

private theorem box11439_8_gram107_run : box11439_8_gram106_left.bind (run row11439Orientation.signs 1 0x4250) = box11439_8_gram107_run0 :=
  box11439_8_gram107_run0_eq

private def box11439_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram107_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram107_left : Option (Grid 12) := box11439_8_gram107_leftRows.map Grid.ofRows
private theorem box11439_8_gram107_left_eq : splitChild? row11439Orientation.signs box11439_8_gram107_run0 0 0 3 5 (-45341255885944) false = box11439_8_gram107_left := by decide +kernel

private def box11439_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram107_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram107_right : Option (Grid 12) := box11439_8_gram107_rightRows.map Grid.ofRows
private theorem box11439_8_gram107_right_eq : splitChild? row11439Orientation.signs box11439_8_gram107_run0 0 0 3 5 (-45341255885944) true = box11439_8_gram107_right := by decide +kernel

private def box11439_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350))).map Grid.toRows)
private def box11439_8_gram108_run0 : Option (Grid 12) := box11439_8_gram108_run0Rows.map Grid.ofRows
private theorem box11439_8_gram108_run0_eq : (box11439_8_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350)) = box11439_8_gram108_run0 := by decide +kernel

private theorem box11439_8_gram108_run : box11439_8_gram107_left.bind (run row11439Orientation.signs 12 0xa432324142502130431032a5a275a7534253405340314350) = box11439_8_gram108_run0 :=
  box11439_8_gram108_run0_eq

def box11439_8_gram108 : Tree 12 := .close 12 0xa432324142502130431032a5a275a7534253405340314350
private theorem box11439_8_gram108_checked : box11439_8_gram108.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram108_run (by decide +kernel)

private def box11439_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram107_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_8_gram109_run0 : Option (Grid 12) := box11439_8_gram109_run0Rows.map Grid.ofRows
private theorem box11439_8_gram109_run0_eq : (box11439_8_gram107_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_8_gram109_run0 := by decide +kernel

private theorem box11439_8_gram109_run : box11439_8_gram107_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_8_gram109_run0 :=
  box11439_8_gram109_run0_eq

private def box11439_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram109_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram109_left : Option (Grid 12) := box11439_8_gram109_leftRows.map Grid.ofRows
private theorem box11439_8_gram109_left_eq : splitChild? row11439Orientation.signs box11439_8_gram109_run0 0 0 3 10 (-45341255885944) false = box11439_8_gram109_left := by decide +kernel

private def box11439_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram109_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram109_right : Option (Grid 12) := box11439_8_gram109_rightRows.map Grid.ofRows
private theorem box11439_8_gram109_right_eq : splitChild? row11439Orientation.signs box11439_8_gram109_run0 0 0 3 10 (-45341255885944) true = box11439_8_gram109_right := by decide +kernel

private theorem box11439_8_gram110_run : box11439_8_gram109_left.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram109_left :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram109_left

private def box11439_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram109_left 0 0 0 5 (136074002417915) false).map Grid.toRows)
private def box11439_8_gram110_left : Option (Grid 12) := box11439_8_gram110_leftRows.map Grid.ofRows
private theorem box11439_8_gram110_left_eq : splitChild? row11439Orientation.signs box11439_8_gram109_left 0 0 0 5 (136074002417915) false = box11439_8_gram110_left := by decide +kernel

private def box11439_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram109_left 0 0 0 5 (136074002417915) true).map Grid.toRows)
private def box11439_8_gram110_right : Option (Grid 12) := box11439_8_gram110_rightRows.map Grid.ofRows
private theorem box11439_8_gram110_right_eq : splitChild? row11439Orientation.signs box11439_8_gram109_left 0 0 0 5 (136074002417915) true = box11439_8_gram110_right := by decide +kernel

private def box11439_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130))).map Grid.toRows)
private def box11439_8_gram111_run0 : Option (Grid 12) := box11439_8_gram111_run0Rows.map Grid.ofRows
private theorem box11439_8_gram111_run0_eq : (box11439_8_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130)) = box11439_8_gram111_run0 := by decide +kernel

private theorem box11439_8_gram111_run : box11439_8_gram110_left.bind (run row11439Orientation.signs 6 0xa253a2433250321021505130) = box11439_8_gram111_run0 :=
  box11439_8_gram111_run0_eq

def box11439_8_gram111 : Tree 12 := .close 6 0xa253a2433250321021505130
private theorem box11439_8_gram111_checked : box11439_8_gram111.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram110_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram111_run (by decide +kernel)

private def box11439_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250))).map Grid.toRows)
private def box11439_8_gram112_run0 : Option (Grid 12) := box11439_8_gram112_run0Rows.map Grid.ofRows
private theorem box11439_8_gram112_run0_eq : (box11439_8_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250)) = box11439_8_gram112_run0 := by decide +kernel

private theorem box11439_8_gram112_run : box11439_8_gram110_right.bind (run row11439Orientation.signs 6 0x3241213032a5a24343504250) = box11439_8_gram112_run0 :=
  box11439_8_gram112_run0_eq

def box11439_8_gram112 : Tree 12 := .close 6 0x3241213032a5a24343504250
private theorem box11439_8_gram112_checked : box11439_8_gram112.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram110_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram112_run (by decide +kernel)

def box11439_8_gram110 : Tree 12 := .split 0 0x0 0 5 (136074002417915) box11439_8_gram111 box11439_8_gram112
private theorem box11439_8_gram110_checked : box11439_8_gram110.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram109_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram110_run box11439_8_gram110_left_eq box11439_8_gram110_right_eq box11439_8_gram111_checked box11439_8_gram112_checked

private def box11439_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5))).map Grid.toRows)
private def box11439_8_gram113_run0 : Option (Grid 12) := box11439_8_gram113_run0Rows.map Grid.ofRows
private theorem box11439_8_gram113_run0_eq : (box11439_8_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5)) = box11439_8_gram113_run0 := by decide +kernel

private theorem box11439_8_gram113_run : box11439_8_gram109_right.bind (run row11439Orientation.signs 5 0x3241213032a5a24343a5) = box11439_8_gram113_run0 :=
  box11439_8_gram113_run0_eq

def box11439_8_gram113 : Tree 12 := .close 5 0x3241213032a5a24343a5
private theorem box11439_8_gram113_checked : box11439_8_gram113.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram109_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram113_run (by decide +kernel)

def box11439_8_gram109 : Tree 12 := .split 2 0x32707053 3 10 (-45341255885944) box11439_8_gram110 box11439_8_gram113
private theorem box11439_8_gram109_checked : box11439_8_gram109.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram107_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram109_run box11439_8_gram109_left_eq box11439_8_gram109_right_eq box11439_8_gram110_checked box11439_8_gram113_checked

def box11439_8_gram107 : Tree 12 := .split 1 0x4250 3 5 (-45341255885944) box11439_8_gram108 box11439_8_gram109
private theorem box11439_8_gram107_checked : box11439_8_gram107.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram107_run box11439_8_gram107_left_eq box11439_8_gram107_right_eq box11439_8_gram108_checked box11439_8_gram109_checked

private def box11439_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350))).map Grid.toRows)
private def box11439_8_gram114_run0 : Option (Grid 12) := box11439_8_gram114_run0Rows.map Grid.ofRows
private theorem box11439_8_gram114_run0_eq : (box11439_8_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350)) = box11439_8_gram114_run0 := by decide +kernel

private theorem box11439_8_gram114_run : box11439_8_gram106_right.bind (run row11439Orientation.signs 9 0xa43232412170425043104053705240314350) = box11439_8_gram114_run0 :=
  box11439_8_gram114_run0_eq

def box11439_8_gram114 : Tree 12 := .close 9 0xa43232412170425043104053705240314350
private theorem box11439_8_gram114_checked : box11439_8_gram114.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram114_run (by decide +kernel)

def box11439_8_gram106 : Tree 12 := .split 2 0x403143a5 0 5 (158842596021880) box11439_8_gram107 box11439_8_gram114
private theorem box11439_8_gram106_checked : box11439_8_gram106.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram96_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram106_run box11439_8_gram106_left_eq box11439_8_gram106_right_eq box11439_8_gram107_checked box11439_8_gram114_checked

def box11439_8_gram96 : Tree 12 := .split 2 0x32707053 3 10 (-68451477373796) box11439_8_gram97 box11439_8_gram106
private theorem box11439_8_gram96_checked : box11439_8_gram96.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram96_run box11439_8_gram96_left_eq box11439_8_gram96_right_eq box11439_8_gram97_checked box11439_8_gram106_checked

def box11439_8_gram94 : Tree 12 := .split 1 0x3270 3 5 (-68451477373796) box11439_8_gram95 box11439_8_gram96
private theorem box11439_8_gram94_checked : box11439_8_gram94.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram70_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram94_run box11439_8_gram94_left_eq box11439_8_gram94_right_eq box11439_8_gram95_checked box11439_8_gram96_checked

def box11439_8_gram70 : Tree 12 := .split 0 0x0 0 5 (113305408813951) box11439_8_gram71 box11439_8_gram94
theorem box11439_8_gram70_checked : box11439_8_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram70_run box11439_8_gram70_left_eq box11439_8_gram70_right_eq box11439_8_gram71_checked box11439_8_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
