module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram947_run : box27686_25_gram946_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram946_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram946_left

private def box27686_25_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram946_left 0 0 3 7 (43297677224781) false).map Grid.toRows)
private def box27686_25_gram947_left : Option (Grid 12) := box27686_25_gram947_leftRows.map Grid.ofRows
private theorem box27686_25_gram947_left_eq : splitChild? row27686Orientation.signs box27686_25_gram946_left 0 0 3 7 (43297677224781) false = box27686_25_gram947_left := by decide +kernel

private def box27686_25_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram946_left 0 0 3 7 (43297677224781) true).map Grid.toRows)
private def box27686_25_gram947_right : Option (Grid 12) := box27686_25_gram947_rightRows.map Grid.ofRows
private theorem box27686_25_gram947_right_eq : splitChild? row27686Orientation.signs box27686_25_gram946_left 0 0 3 7 (43297677224781) true = box27686_25_gram947_right := by decide +kernel

private theorem box27686_25_gram948_run : box27686_25_gram947_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram947_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram947_left

private def box27686_25_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram947_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram948_left : Option (Grid 12) := box27686_25_gram948_leftRows.map Grid.ofRows
private theorem box27686_25_gram948_left_eq : splitChild? row27686Orientation.signs box27686_25_gram947_left 0 0 1 7 (-95180821442664) false = box27686_25_gram948_left := by decide +kernel

private def box27686_25_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram947_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram948_right : Option (Grid 12) := box27686_25_gram948_rightRows.map Grid.ofRows
private theorem box27686_25_gram948_right_eq : splitChild? row27686Orientation.signs box27686_25_gram947_left 0 0 1 7 (-95180821442664) true = box27686_25_gram948_right := by decide +kernel

private def box27686_25_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram948_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_25_gram949_run0 : Option (Grid 12) := box27686_25_gram949_run0Rows.map Grid.ofRows
private theorem box27686_25_gram949_run0_eq : (box27686_25_gram948_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_25_gram949_run0 := by decide +kernel

private theorem box27686_25_gram949_run : box27686_25_gram948_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_25_gram949_run0 :=
  box27686_25_gram949_run0_eq

private def box27686_25_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram949_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram949_left : Option (Grid 12) := box27686_25_gram949_leftRows.map Grid.ofRows
private theorem box27686_25_gram949_left_eq : splitChild? row27686Orientation.signs box27686_25_gram949_run0 0 0 1 10 (49816930048273) false = box27686_25_gram949_left := by decide +kernel

private def box27686_25_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram949_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram949_right : Option (Grid 12) := box27686_25_gram949_rightRows.map Grid.ofRows
private theorem box27686_25_gram949_right_eq : splitChild? row27686Orientation.signs box27686_25_gram949_run0 0 0 1 10 (49816930048273) true = box27686_25_gram949_right := by decide +kernel

private def box27686_25_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram949_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram950_run0 : Option (Grid 12) := box27686_25_gram950_run0Rows.map Grid.ofRows
private theorem box27686_25_gram950_run0_eq : (box27686_25_gram949_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram950_run0 := by decide +kernel

private theorem box27686_25_gram950_run : box27686_25_gram949_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram950_run0 :=
  box27686_25_gram950_run0_eq

private def box27686_25_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram950_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram950_left : Option (Grid 12) := box27686_25_gram950_leftRows.map Grid.ofRows
private theorem box27686_25_gram950_left_eq : splitChild? row27686Orientation.signs box27686_25_gram950_run0 0 0 3 7 (31491043460220) false = box27686_25_gram950_left := by decide +kernel

private def box27686_25_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram950_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram950_right : Option (Grid 12) := box27686_25_gram950_rightRows.map Grid.ofRows
private theorem box27686_25_gram950_right_eq : splitChild? row27686Orientation.signs box27686_25_gram950_run0 0 0 3 7 (31491043460220) true = box27686_25_gram950_right := by decide +kernel

private def box27686_25_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram950_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram951_run0 : Option (Grid 12) := box27686_25_gram951_run0Rows.map Grid.ofRows
private theorem box27686_25_gram951_run0_eq : (box27686_25_gram950_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_25_gram951_run0 := by decide +kernel

private theorem box27686_25_gram951_run : box27686_25_gram950_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_25_gram951_run0 :=
  box27686_25_gram951_run0_eq

def box27686_25_gram951 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_25_gram951_checked : box27686_25_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram951_run (by decide +kernel)

private def box27686_25_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram950_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_25_gram952_run0 : Option (Grid 12) := box27686_25_gram952_run0Rows.map Grid.ofRows
private theorem box27686_25_gram952_run0_eq : (box27686_25_gram950_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_25_gram952_run0 := by decide +kernel

private theorem box27686_25_gram952_run : box27686_25_gram950_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_25_gram952_run0 :=
  box27686_25_gram952_run0_eq

private def box27686_25_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram952_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram952_left : Option (Grid 12) := box27686_25_gram952_leftRows.map Grid.ofRows
private theorem box27686_25_gram952_left_eq : splitChild? row27686Orientation.signs box27686_25_gram952_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram952_left := by decide +kernel

private def box27686_25_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram952_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram952_right : Option (Grid 12) := box27686_25_gram952_rightRows.map Grid.ofRows
private theorem box27686_25_gram952_right_eq : splitChild? row27686Orientation.signs box27686_25_gram952_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram952_right := by decide +kernel

private def box27686_25_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram952_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_25_gram953_run0 : Option (Grid 12) := box27686_25_gram953_run0Rows.map Grid.ofRows
private theorem box27686_25_gram953_run0_eq : (box27686_25_gram952_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_25_gram953_run0 := by decide +kernel

private theorem box27686_25_gram953_run : box27686_25_gram952_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_25_gram953_run0 :=
  box27686_25_gram953_run0_eq

def box27686_25_gram953 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_25_gram953_checked : box27686_25_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram952_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram953_run (by decide +kernel)

private def box27686_25_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram952_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031))).map Grid.toRows)
private def box27686_25_gram954_run0 : Option (Grid 12) := box27686_25_gram954_run0Rows.map Grid.ofRows
private theorem box27686_25_gram954_run0_eq : (box27686_25_gram952_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031)) = box27686_25_gram954_run0 := by decide +kernel

private theorem box27686_25_gram954_run : box27686_25_gram952_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031) = box27686_25_gram954_run0 :=
  box27686_25_gram954_run0_eq

def box27686_25_gram954 : Tree 12 := .close 8 0x8741849098108073914387a143717031
private theorem box27686_25_gram954_checked : box27686_25_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram952_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram954_run (by decide +kernel)

def box27686_25_gram952 : Tree 12 := .split 2 0x87a3a371 1 7 (-106521794291262) box27686_25_gram953 box27686_25_gram954
private theorem box27686_25_gram952_checked : box27686_25_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram950_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram952_run box27686_25_gram952_left_eq box27686_25_gram952_right_eq box27686_25_gram953_checked box27686_25_gram954_checked

def box27686_25_gram950 : Tree 12 := .split 1 0xa471 3 7 (31491043460220) box27686_25_gram951 box27686_25_gram952
private theorem box27686_25_gram950_checked : box27686_25_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram949_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram950_run box27686_25_gram950_left_eq box27686_25_gram950_right_eq box27686_25_gram951_checked box27686_25_gram952_checked

private def box27686_25_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram949_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram955_run0 : Option (Grid 12) := box27686_25_gram955_run0Rows.map Grid.ofRows
private theorem box27686_25_gram955_run0_eq : (box27686_25_gram949_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram955_run0 := by decide +kernel

private theorem box27686_25_gram955_run : box27686_25_gram949_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram955_run0 :=
  box27686_25_gram955_run0_eq

private def box27686_25_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram955_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram955_left : Option (Grid 12) := box27686_25_gram955_leftRows.map Grid.ofRows
private theorem box27686_25_gram955_left_eq : splitChild? row27686Orientation.signs box27686_25_gram955_run0 0 0 3 7 (31491043460220) false = box27686_25_gram955_left := by decide +kernel

private def box27686_25_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram955_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram955_right : Option (Grid 12) := box27686_25_gram955_rightRows.map Grid.ofRows
private theorem box27686_25_gram955_right_eq : splitChild? row27686Orientation.signs box27686_25_gram955_run0 0 0 3 7 (31491043460220) true = box27686_25_gram955_right := by decide +kernel

private def box27686_25_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram955_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram956_run0 : Option (Grid 12) := box27686_25_gram956_run0Rows.map Grid.ofRows
private theorem box27686_25_gram956_run0_eq : (box27686_25_gram955_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_25_gram956_run0 := by decide +kernel

private theorem box27686_25_gram956_run : box27686_25_gram955_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_25_gram956_run0 :=
  box27686_25_gram956_run0_eq

def box27686_25_gram956 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_25_gram956_checked : box27686_25_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram955_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram956_run (by decide +kernel)

private def box27686_25_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram955_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram957_run0 : Option (Grid 12) := box27686_25_gram957_run0Rows.map Grid.ofRows
private theorem box27686_25_gram957_run0_eq : (box27686_25_gram955_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_25_gram957_run0 := by decide +kernel

private theorem box27686_25_gram957_run : box27686_25_gram955_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_25_gram957_run0 :=
  box27686_25_gram957_run0_eq

def box27686_25_gram957 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_25_gram957_checked : box27686_25_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram955_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram957_run (by decide +kernel)

def box27686_25_gram955 : Tree 12 := .split 1 0xa471 3 7 (31491043460220) box27686_25_gram956 box27686_25_gram957
private theorem box27686_25_gram955_checked : box27686_25_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram955_run box27686_25_gram955_left_eq box27686_25_gram955_right_eq box27686_25_gram956_checked box27686_25_gram957_checked

def box27686_25_gram949 : Tree 12 := .split 1 0x8471 1 10 (49816930048273) box27686_25_gram950 box27686_25_gram955
private theorem box27686_25_gram949_checked : box27686_25_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram948_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram949_run box27686_25_gram949_left_eq box27686_25_gram949_right_eq box27686_25_gram950_checked box27686_25_gram955_checked

private def box27686_25_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram948_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_25_gram958_run0 : Option (Grid 12) := box27686_25_gram958_run0Rows.map Grid.ofRows
private theorem box27686_25_gram958_run0_eq : (box27686_25_gram948_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_25_gram958_run0 := by decide +kernel

private theorem box27686_25_gram958_run : box27686_25_gram948_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_25_gram958_run0 :=
  box27686_25_gram958_run0_eq

private def box27686_25_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram958_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram958_left : Option (Grid 12) := box27686_25_gram958_leftRows.map Grid.ofRows
private theorem box27686_25_gram958_left_eq : splitChild? row27686Orientation.signs box27686_25_gram958_run0 0 0 1 10 (49816930048273) false = box27686_25_gram958_left := by decide +kernel

private def box27686_25_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram958_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram958_right : Option (Grid 12) := box27686_25_gram958_rightRows.map Grid.ofRows
private theorem box27686_25_gram958_right_eq : splitChild? row27686Orientation.signs box27686_25_gram958_run0 0 0 1 10 (49816930048273) true = box27686_25_gram958_right := by decide +kernel

private def box27686_25_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram958_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471))).map Grid.toRows)
private def box27686_25_gram959_run0 : Option (Grid 12) := box27686_25_gram959_run0Rows.map Grid.ofRows
private theorem box27686_25_gram959_run0_eq : (box27686_25_gram958_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471)) = box27686_25_gram959_run0 := by decide +kernel

private theorem box27686_25_gram959_run : box27686_25_gram958_left.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471) = box27686_25_gram959_run0 :=
  box27686_25_gram959_run0_eq

def box27686_25_gram959 : Tree 12 := .close 8 0x917497839180984084a7807387a1a471
private theorem box27686_25_gram959_checked : box27686_25_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram958_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram959_run (by decide +kernel)

private def box27686_25_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram958_right.bind (run row27686Orientation.signs 14 0x973171949174978387a19180984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_25_gram960_run0 : Option (Grid 12) := box27686_25_gram960_run0Rows.map Grid.ofRows
private theorem box27686_25_gram960_run0_eq : (box27686_25_gram958_right.bind (run row27686Orientation.signs 14 0x973171949174978387a19180984084a78173807387a187a3a471a371)) = box27686_25_gram960_run0 := by decide +kernel

private theorem box27686_25_gram960_run : box27686_25_gram958_right.bind (run row27686Orientation.signs 14 0x973171949174978387a19180984084a78173807387a187a3a471a371) = box27686_25_gram960_run0 :=
  box27686_25_gram960_run0_eq

def box27686_25_gram960 : Tree 12 := .close 14 0x973171949174978387a19180984084a78173807387a187a3a471a371
private theorem box27686_25_gram960_checked : box27686_25_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram958_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram960_run (by decide +kernel)

def box27686_25_gram958 : Tree 12 := .split 2 0x84717031 1 10 (49816930048273) box27686_25_gram959 box27686_25_gram960
private theorem box27686_25_gram958_checked : box27686_25_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram958_run box27686_25_gram958_left_eq box27686_25_gram958_right_eq box27686_25_gram959_checked box27686_25_gram960_checked

def box27686_25_gram948 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram949 box27686_25_gram958
private theorem box27686_25_gram948_checked : box27686_25_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram947_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram948_run box27686_25_gram948_left_eq box27686_25_gram948_right_eq box27686_25_gram949_checked box27686_25_gram958_checked

private theorem box27686_25_gram961_run : box27686_25_gram947_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram947_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram947_right

private def box27686_25_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram947_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram961_left : Option (Grid 12) := box27686_25_gram961_leftRows.map Grid.ofRows
private theorem box27686_25_gram961_left_eq : splitChild? row27686Orientation.signs box27686_25_gram947_right 0 0 1 7 (-95180821442664) false = box27686_25_gram961_left := by decide +kernel

private def box27686_25_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram947_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram961_right : Option (Grid 12) := box27686_25_gram961_rightRows.map Grid.ofRows
private theorem box27686_25_gram961_right_eq : splitChild? row27686Orientation.signs box27686_25_gram947_right 0 0 1 7 (-95180821442664) true = box27686_25_gram961_right := by decide +kernel

private def box27686_25_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram961_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_25_gram962_run0 : Option (Grid 12) := box27686_25_gram962_run0Rows.map Grid.ofRows
private theorem box27686_25_gram962_run0_eq : (box27686_25_gram961_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_25_gram962_run0 := by decide +kernel

private theorem box27686_25_gram962_run : box27686_25_gram961_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_25_gram962_run0 :=
  box27686_25_gram962_run0_eq

private def box27686_25_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram962_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram962_left : Option (Grid 12) := box27686_25_gram962_leftRows.map Grid.ofRows
private theorem box27686_25_gram962_left_eq : splitChild? row27686Orientation.signs box27686_25_gram962_run0 0 0 1 10 (49816930048273) false = box27686_25_gram962_left := by decide +kernel

private def box27686_25_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram962_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram962_right : Option (Grid 12) := box27686_25_gram962_rightRows.map Grid.ofRows
private theorem box27686_25_gram962_right_eq : splitChild? row27686Orientation.signs box27686_25_gram962_run0 0 0 1 10 (49816930048273) true = box27686_25_gram962_right := by decide +kernel

private def box27686_25_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram962_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_25_gram963_run0 : Option (Grid 12) := box27686_25_gram963_run0Rows.map Grid.ofRows
private theorem box27686_25_gram963_run0_eq : (box27686_25_gram962_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_25_gram963_run0 := by decide +kernel

private theorem box27686_25_gram963_run : box27686_25_gram962_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_25_gram963_run0 :=
  box27686_25_gram963_run0_eq

private def box27686_25_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram963_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram963_left : Option (Grid 12) := box27686_25_gram963_leftRows.map Grid.ofRows
private theorem box27686_25_gram963_left_eq : splitChild? row27686Orientation.signs box27686_25_gram963_run0 0 0 3 7 (55104310989342) false = box27686_25_gram963_left := by decide +kernel

private def box27686_25_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram963_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram963_right : Option (Grid 12) := box27686_25_gram963_rightRows.map Grid.ofRows
private theorem box27686_25_gram963_right_eq : splitChild? row27686Orientation.signs box27686_25_gram963_run0 0 0 3 7 (55104310989342) true = box27686_25_gram963_right := by decide +kernel

private theorem box27686_25_gram964_run : box27686_25_gram963_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram963_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram963_left

private def box27686_25_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram963_left 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram964_left : Option (Grid 12) := box27686_25_gram964_leftRows.map Grid.ofRows
private theorem box27686_25_gram964_left_eq : splitChild? row27686Orientation.signs box27686_25_gram963_left 0 0 1 7 (-106521794291262) false = box27686_25_gram964_left := by decide +kernel

private def box27686_25_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram963_left 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram964_right : Option (Grid 12) := box27686_25_gram964_rightRows.map Grid.ofRows
private theorem box27686_25_gram964_right_eq : splitChild? row27686Orientation.signs box27686_25_gram963_left 0 0 1 7 (-106521794291262) true = box27686_25_gram964_right := by decide +kernel

private def box27686_25_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram964_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_25_gram965_run0 : Option (Grid 12) := box27686_25_gram965_run0Rows.map Grid.ofRows
private theorem box27686_25_gram965_run0_eq : (box27686_25_gram964_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_25_gram965_run0 := by decide +kernel

private theorem box27686_25_gram965_run : box27686_25_gram964_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_25_gram965_run0 :=
  box27686_25_gram965_run0_eq

def box27686_25_gram965 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_25_gram965_checked : box27686_25_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram964_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram965_run (by decide +kernel)

private def box27686_25_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram964_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371))).map Grid.toRows)
private def box27686_25_gram966_run0 : Option (Grid 12) := box27686_25_gram966_run0Rows.map Grid.ofRows
private theorem box27686_25_gram966_run0_eq : (box27686_25_gram964_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371)) = box27686_25_gram966_run0 := by decide +kernel

private theorem box27686_25_gram966_run : box27686_25_gram964_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371) = box27686_25_gram966_run0 :=
  box27686_25_gram966_run0_eq

def box27686_25_gram966 : Tree 12 := .close 10 0x849384a19871974184a787a39143a471a3714371
private theorem box27686_25_gram966_checked : box27686_25_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram964_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram966_run (by decide +kernel)

def box27686_25_gram964 : Tree 12 := .split 0 0x0 1 7 (-106521794291262) box27686_25_gram965 box27686_25_gram966
private theorem box27686_25_gram964_checked : box27686_25_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram963_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram964_run box27686_25_gram964_left_eq box27686_25_gram964_right_eq box27686_25_gram965_checked box27686_25_gram966_checked

private def box27686_25_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram963_right.bind (run row27686Orientation.signs 13 0x8273a25121303210213032102130321021303210917321733271))).map Grid.toRows)
private def box27686_25_gram967_run0 : Option (Grid 12) := box27686_25_gram967_run0Rows.map Grid.ofRows
private theorem box27686_25_gram967_run0_eq : (box27686_25_gram963_right.bind (run row27686Orientation.signs 13 0x8273a25121303210213032102130321021303210917321733271)) = box27686_25_gram967_run0 := by decide +kernel

private theorem box27686_25_gram967_run : box27686_25_gram963_right.bind (run row27686Orientation.signs 13 0x8273a25121303210213032102130321021303210917321733271) = box27686_25_gram967_run0 :=
  box27686_25_gram967_run0_eq

private def box27686_25_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram967_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram967_left : Option (Grid 12) := box27686_25_gram967_leftRows.map Grid.ofRows
private theorem box27686_25_gram967_left_eq : splitChild? row27686Orientation.signs box27686_25_gram967_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram967_left := by decide +kernel

private def box27686_25_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram967_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram967_right : Option (Grid 12) := box27686_25_gram967_rightRows.map Grid.ofRows
private theorem box27686_25_gram967_right_eq : splitChild? row27686Orientation.signs box27686_25_gram967_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram967_right := by decide +kernel

private def box27686_25_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram967_left.bind (run row27686Orientation.signs 13 0x987387a197419830917491738073873282a1a271327187317031))).map Grid.toRows)
private def box27686_25_gram968_run0 : Option (Grid 12) := box27686_25_gram968_run0Rows.map Grid.ofRows
private theorem box27686_25_gram968_run0_eq : (box27686_25_gram967_left.bind (run row27686Orientation.signs 13 0x987387a197419830917491738073873282a1a271327187317031)) = box27686_25_gram968_run0 := by decide +kernel

private theorem box27686_25_gram968_run : box27686_25_gram967_left.bind (run row27686Orientation.signs 13 0x987387a197419830917491738073873282a1a271327187317031) = box27686_25_gram968_run0 :=
  box27686_25_gram968_run0_eq

def box27686_25_gram968 : Tree 12 := .close 13 0x987387a197419830917491738073873282a1a271327187317031
private theorem box27686_25_gram968_checked : box27686_25_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram967_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram968_run (by decide +kernel)

private def box27686_25_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram967_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371))).map Grid.toRows)
private def box27686_25_gram969_run0 : Option (Grid 12) := box27686_25_gram969_run0Rows.map Grid.ofRows
private theorem box27686_25_gram969_run0_eq : (box27686_25_gram967_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371)) = box27686_25_gram969_run0 := by decide +kernel

private theorem box27686_25_gram969_run : box27686_25_gram967_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371) = box27686_25_gram969_run0 :=
  box27686_25_gram969_run0_eq

def box27686_25_gram969 : Tree 12 := .close 10 0xa9839871a9419741a34187a39143a471a3714371
private theorem box27686_25_gram969_checked : box27686_25_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram969_run (by decide +kernel)

def box27686_25_gram967 : Tree 12 := .split 13 0x8273a25121303210213032102130321021303210917321733271 1 7 (-106521794291262) box27686_25_gram968 box27686_25_gram969
private theorem box27686_25_gram967_checked : box27686_25_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram963_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram967_run box27686_25_gram967_left_eq box27686_25_gram967_right_eq box27686_25_gram968_checked box27686_25_gram969_checked

def box27686_25_gram963 : Tree 12 := .split 2 0xa341a471 3 7 (55104310989342) box27686_25_gram964 box27686_25_gram967
private theorem box27686_25_gram963_checked : box27686_25_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram962_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram963_run box27686_25_gram963_left_eq box27686_25_gram963_right_eq box27686_25_gram964_checked box27686_25_gram967_checked

private def box27686_25_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram962_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_25_gram970_run0 : Option (Grid 12) := box27686_25_gram970_run0Rows.map Grid.ofRows
private theorem box27686_25_gram970_run0_eq : (box27686_25_gram962_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_25_gram970_run0 := by decide +kernel

private theorem box27686_25_gram970_run : box27686_25_gram962_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_25_gram970_run0 :=
  box27686_25_gram970_run0_eq

private def box27686_25_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram970_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram970_left : Option (Grid 12) := box27686_25_gram970_leftRows.map Grid.ofRows
private theorem box27686_25_gram970_left_eq : splitChild? row27686Orientation.signs box27686_25_gram970_run0 0 0 3 7 (55104310989342) false = box27686_25_gram970_left := by decide +kernel

private def box27686_25_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram970_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram970_right : Option (Grid 12) := box27686_25_gram970_rightRows.map Grid.ofRows
private theorem box27686_25_gram970_right_eq : splitChild? row27686Orientation.signs box27686_25_gram970_run0 0 0 3 7 (55104310989342) true = box27686_25_gram970_right := by decide +kernel

private def box27686_25_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram970_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram971_run0 : Option (Grid 12) := box27686_25_gram971_run0Rows.map Grid.ofRows
private theorem box27686_25_gram971_run0_eq : (box27686_25_gram970_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram971_run0 := by decide +kernel

private theorem box27686_25_gram971_run : box27686_25_gram970_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram971_run0 :=
  box27686_25_gram971_run0_eq

private def box27686_25_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram971_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram971_left : Option (Grid 12) := box27686_25_gram971_leftRows.map Grid.ofRows
private theorem box27686_25_gram971_left_eq : splitChild? row27686Orientation.signs box27686_25_gram971_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram971_left := by decide +kernel

private def box27686_25_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram971_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram971_right : Option (Grid 12) := box27686_25_gram971_rightRows.map Grid.ofRows
private theorem box27686_25_gram971_right_eq : splitChild? row27686Orientation.signs box27686_25_gram971_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram971_right := by decide +kernel

private def box27686_25_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram971_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_25_gram972_run0 : Option (Grid 12) := box27686_25_gram972_run0Rows.map Grid.ofRows
private theorem box27686_25_gram972_run0_eq : (box27686_25_gram971_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_25_gram972_run0 := by decide +kernel

private theorem box27686_25_gram972_run : box27686_25_gram971_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_25_gram972_run0 :=
  box27686_25_gram972_run0_eq

def box27686_25_gram972 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_25_gram972_checked : box27686_25_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram972_run (by decide +kernel)

private def box27686_25_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram971_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_25_gram973_run0 : Option (Grid 12) := box27686_25_gram973_run0Rows.map Grid.ofRows
private theorem box27686_25_gram973_run0_eq : (box27686_25_gram971_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371)) = box27686_25_gram973_run0 := by decide +kernel

private theorem box27686_25_gram973_run : box27686_25_gram971_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371) = box27686_25_gram973_run0 :=
  box27686_25_gram973_run0_eq

def box27686_25_gram973 : Tree 12 := .close 11 0x419391839873817387a19871974187a39143a3714371
private theorem box27686_25_gram973_checked : box27686_25_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram973_run (by decide +kernel)

def box27686_25_gram971 : Tree 12 := .split 1 0x9173 1 7 (-106521794291262) box27686_25_gram972 box27686_25_gram973
private theorem box27686_25_gram971_checked : box27686_25_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram971_run box27686_25_gram971_left_eq box27686_25_gram971_right_eq box27686_25_gram972_checked box27686_25_gram973_checked

private def box27686_25_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram970_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram974_run0 : Option (Grid 12) := box27686_25_gram974_run0Rows.map Grid.ofRows
private theorem box27686_25_gram974_run0_eq : (box27686_25_gram970_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram974_run0 := by decide +kernel

private theorem box27686_25_gram974_run : box27686_25_gram970_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram974_run0 :=
  box27686_25_gram974_run0_eq

private def box27686_25_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram974_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram974_left : Option (Grid 12) := box27686_25_gram974_leftRows.map Grid.ofRows
private theorem box27686_25_gram974_left_eq : splitChild? row27686Orientation.signs box27686_25_gram974_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram974_left := by decide +kernel

private def box27686_25_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram974_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram974_right : Option (Grid 12) := box27686_25_gram974_rightRows.map Grid.ofRows
private theorem box27686_25_gram974_right_eq : splitChild? row27686Orientation.signs box27686_25_gram974_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram974_right := by decide +kernel

private def box27686_25_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram974_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_25_gram975_run0 : Option (Grid 12) := box27686_25_gram975_run0Rows.map Grid.ofRows
private theorem box27686_25_gram975_run0_eq : (box27686_25_gram974_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_25_gram975_run0 := by decide +kernel

private theorem box27686_25_gram975_run : box27686_25_gram974_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_25_gram975_run0 :=
  box27686_25_gram975_run0_eq

def box27686_25_gram975 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_25_gram975_checked : box27686_25_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram975_run (by decide +kernel)

private def box27686_25_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram974_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_25_gram976_run0 : Option (Grid 12) := box27686_25_gram976_run0Rows.map Grid.ofRows
private theorem box27686_25_gram976_run0_eq : (box27686_25_gram974_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371)) = box27686_25_gram976_run0 := by decide +kernel

private theorem box27686_25_gram976_run : box27686_25_gram974_right.bind (run row27686Orientation.signs 11 0x419391839873817387a19871974187a39143a3714371) = box27686_25_gram976_run0 :=
  box27686_25_gram976_run0_eq

def box27686_25_gram976 : Tree 12 := .close 11 0x419391839873817387a19871974187a39143a3714371
private theorem box27686_25_gram976_checked : box27686_25_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram976_run (by decide +kernel)

def box27686_25_gram974 : Tree 12 := .split 1 0x9173 1 7 (-106521794291262) box27686_25_gram975 box27686_25_gram976
private theorem box27686_25_gram974_checked : box27686_25_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram970_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram974_run box27686_25_gram974_left_eq box27686_25_gram974_right_eq box27686_25_gram975_checked box27686_25_gram976_checked

def box27686_25_gram970 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (55104310989342) box27686_25_gram971 box27686_25_gram974
private theorem box27686_25_gram970_checked : box27686_25_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram970_run box27686_25_gram970_left_eq box27686_25_gram970_right_eq box27686_25_gram971_checked box27686_25_gram974_checked

def box27686_25_gram962 : Tree 12 := .split 1 0x4371 1 10 (49816930048273) box27686_25_gram963 box27686_25_gram970
private theorem box27686_25_gram962_checked : box27686_25_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram961_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram962_run box27686_25_gram962_left_eq box27686_25_gram962_right_eq box27686_25_gram963_checked box27686_25_gram970_checked

private def box27686_25_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram961_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_25_gram977_run0 : Option (Grid 12) := box27686_25_gram977_run0Rows.map Grid.ofRows
private theorem box27686_25_gram977_run0_eq : (box27686_25_gram961_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_25_gram977_run0 := by decide +kernel

private theorem box27686_25_gram977_run : box27686_25_gram961_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_25_gram977_run0 :=
  box27686_25_gram977_run0_eq

private def box27686_25_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram977_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram977_left : Option (Grid 12) := box27686_25_gram977_leftRows.map Grid.ofRows
private theorem box27686_25_gram977_left_eq : splitChild? row27686Orientation.signs box27686_25_gram977_run0 0 0 1 10 (49816930048273) false = box27686_25_gram977_left := by decide +kernel

private def box27686_25_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram977_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram977_right : Option (Grid 12) := box27686_25_gram977_rightRows.map Grid.ofRows
private theorem box27686_25_gram977_right_eq : splitChild? row27686Orientation.signs box27686_25_gram977_run0 0 0 1 10 (49816930048273) true = box27686_25_gram977_right := by decide +kernel

private def box27686_25_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram977_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_25_gram978_run0 : Option (Grid 12) := box27686_25_gram978_run0Rows.map Grid.ofRows
private theorem box27686_25_gram978_run0_eq : (box27686_25_gram977_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_25_gram978_run0 := by decide +kernel

private theorem box27686_25_gram978_run : box27686_25_gram977_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_25_gram978_run0 :=
  box27686_25_gram978_run0_eq

def box27686_25_gram978 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_25_gram978_checked : box27686_25_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram977_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram978_run (by decide +kernel)

private def box27686_25_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram977_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram979_run0 : Option (Grid 12) := box27686_25_gram979_run0Rows.map Grid.ofRows
private theorem box27686_25_gram979_run0_eq : (box27686_25_gram977_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram979_run0 := by decide +kernel

private theorem box27686_25_gram979_run : box27686_25_gram977_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram979_run0 :=
  box27686_25_gram979_run0_eq

private def box27686_25_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram979_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram979_left : Option (Grid 12) := box27686_25_gram979_leftRows.map Grid.ofRows
private theorem box27686_25_gram979_left_eq : splitChild? row27686Orientation.signs box27686_25_gram979_run0 0 0 3 7 (55104310989342) false = box27686_25_gram979_left := by decide +kernel

private def box27686_25_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram979_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram979_right : Option (Grid 12) := box27686_25_gram979_rightRows.map Grid.ofRows
private theorem box27686_25_gram979_right_eq : splitChild? row27686Orientation.signs box27686_25_gram979_run0 0 0 3 7 (55104310989342) true = box27686_25_gram979_right := by decide +kernel

private def box27686_25_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram979_left.bind (run row27686Orientation.signs 8 0x9174978391809830807387a187a3a371))).map Grid.toRows)
private def box27686_25_gram980_run0 : Option (Grid 12) := box27686_25_gram980_run0Rows.map Grid.ofRows
private theorem box27686_25_gram980_run0_eq : (box27686_25_gram979_left.bind (run row27686Orientation.signs 8 0x9174978391809830807387a187a3a371)) = box27686_25_gram980_run0 := by decide +kernel

private theorem box27686_25_gram980_run : box27686_25_gram979_left.bind (run row27686Orientation.signs 8 0x9174978391809830807387a187a3a371) = box27686_25_gram980_run0 :=
  box27686_25_gram980_run0_eq

def box27686_25_gram980 : Tree 12 := .close 8 0x9174978391809830807387a187a3a371
private theorem box27686_25_gram980_checked : box27686_25_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram980_run (by decide +kernel)

private def box27686_25_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram979_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_25_gram981_run0 : Option (Grid 12) := box27686_25_gram981_run0Rows.map Grid.ofRows
private theorem box27686_25_gram981_run0_eq : (box27686_25_gram979_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371)) = box27686_25_gram981_run0 := by decide +kernel

private theorem box27686_25_gram981_run : box27686_25_gram979_right.bind (run row27686Orientation.signs 8 0x81748490983084a7807387a187a3a371) = box27686_25_gram981_run0 :=
  box27686_25_gram981_run0_eq

def box27686_25_gram981 : Tree 12 := .close 8 0x81748490983084a7807387a187a3a371
private theorem box27686_25_gram981_checked : box27686_25_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram981_run (by decide +kernel)

def box27686_25_gram979 : Tree 12 := .split 1 0xa471 3 7 (55104310989342) box27686_25_gram980 box27686_25_gram981
private theorem box27686_25_gram979_checked : box27686_25_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram977_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram979_run box27686_25_gram979_left_eq box27686_25_gram979_right_eq box27686_25_gram980_checked box27686_25_gram981_checked

def box27686_25_gram977 : Tree 12 := .split 2 0x84717031 1 10 (49816930048273) box27686_25_gram978 box27686_25_gram979
private theorem box27686_25_gram977_checked : box27686_25_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram961_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram977_run box27686_25_gram977_left_eq box27686_25_gram977_right_eq box27686_25_gram978_checked box27686_25_gram979_checked

def box27686_25_gram961 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram962 box27686_25_gram977
private theorem box27686_25_gram961_checked : box27686_25_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram947_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram961_run box27686_25_gram961_left_eq box27686_25_gram961_right_eq box27686_25_gram962_checked box27686_25_gram977_checked

def box27686_25_gram947 : Tree 12 := .split 0 0x0 3 7 (43297677224781) box27686_25_gram948 box27686_25_gram961
theorem box27686_25_gram947_checked : box27686_25_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram946_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram947_run box27686_25_gram947_left_eq box27686_25_gram947_right_eq box27686_25_gram948_checked box27686_25_gram961_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
