module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box12.Bounds

/-! # Gram checks for row 12266 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12266_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_12_gram61_run0 : Option (Grid 12) := box12266_12_gram61_run0Rows.map Grid.ofRows
private theorem box12266_12_gram61_run0_eq : (box12266_12_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_12_gram61_run0 := by decide +kernel

private theorem box12266_12_gram61_run : box12266_12_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_12_gram61_run0 :=
  box12266_12_gram61_run0_eq

private def box12266_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram61_run0 0 0 3 6 (115134239152676) false).map Grid.toRows)
private def box12266_12_gram61_left : Option (Grid 12) := box12266_12_gram61_leftRows.map Grid.ofRows
private theorem box12266_12_gram61_left_eq : splitChild? row12266Orientation.signs box12266_12_gram61_run0 0 0 3 6 (115134239152676) false = box12266_12_gram61_left := by decide +kernel

private def box12266_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram61_run0 0 0 3 6 (115134239152676) true).map Grid.toRows)
private def box12266_12_gram61_right : Option (Grid 12) := box12266_12_gram61_rightRows.map Grid.ofRows
private theorem box12266_12_gram61_right_eq : splitChild? row12266Orientation.signs box12266_12_gram61_run0 0 0 3 6 (115134239152676) true = box12266_12_gram61_right := by decide +kernel

private theorem box12266_12_gram62_run : box12266_12_gram61_left.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram61_left :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram61_left

private def box12266_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram61_left 0 0 3 4 (72088758595503) false).map Grid.toRows)
private def box12266_12_gram62_left : Option (Grid 12) := box12266_12_gram62_leftRows.map Grid.ofRows
private theorem box12266_12_gram62_left_eq : splitChild? row12266Orientation.signs box12266_12_gram61_left 0 0 3 4 (72088758595503) false = box12266_12_gram62_left := by decide +kernel

private def box12266_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram61_left 0 0 3 4 (72088758595503) true).map Grid.toRows)
private def box12266_12_gram62_right : Option (Grid 12) := box12266_12_gram62_rightRows.map Grid.ofRows
private theorem box12266_12_gram62_right_eq : splitChild? row12266Orientation.signs box12266_12_gram61_left 0 0 3 4 (72088758595503) true = box12266_12_gram62_right := by decide +kernel

private def box12266_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram62_left.bind (run row12266Orientation.signs 3 0xa79474314031))).map Grid.toRows)
private def box12266_12_gram63_run0 : Option (Grid 12) := box12266_12_gram63_run0Rows.map Grid.ofRows
private theorem box12266_12_gram63_run0_eq : (box12266_12_gram62_left.bind (run row12266Orientation.signs 3 0xa79474314031)) = box12266_12_gram63_run0 := by decide +kernel

private theorem box12266_12_gram63_run : box12266_12_gram62_left.bind (run row12266Orientation.signs 3 0xa79474314031) = box12266_12_gram63_run0 :=
  box12266_12_gram63_run0_eq

private def box12266_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram63_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box12266_12_gram63_left : Option (Grid 12) := box12266_12_gram63_leftRows.map Grid.ofRows
private theorem box12266_12_gram63_left_eq : splitChild? row12266Orientation.signs box12266_12_gram63_run0 0 0 4 6 (-72088758595504) false = box12266_12_gram63_left := by decide +kernel

private def box12266_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram63_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box12266_12_gram63_right : Option (Grid 12) := box12266_12_gram63_rightRows.map Grid.ofRows
private theorem box12266_12_gram63_right_eq : splitChild? row12266Orientation.signs box12266_12_gram63_run0 0 0 4 6 (-72088758595504) true = box12266_12_gram63_right := by decide +kernel

private def box12266_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram63_left.bind (run row12266Orientation.signs 7 0x9174749391439341917474a691a4))).map Grid.toRows)
private def box12266_12_gram64_run0 : Option (Grid 12) := box12266_12_gram64_run0Rows.map Grid.ofRows
private theorem box12266_12_gram64_run0_eq : (box12266_12_gram63_left.bind (run row12266Orientation.signs 7 0x9174749391439341917474a691a4)) = box12266_12_gram64_run0 := by decide +kernel

private theorem box12266_12_gram64_run : box12266_12_gram63_left.bind (run row12266Orientation.signs 7 0x9174749391439341917474a691a4) = box12266_12_gram64_run0 :=
  box12266_12_gram64_run0_eq

def box12266_12_gram64 : Tree 12 := .close 7 0x9174749391439341917474a691a4
private theorem box12266_12_gram64_checked : box12266_12_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram64_run (by decide +kernel)

private def box12266_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram63_right.bind (run row12266Orientation.signs 4 0x6073704374966043))).map Grid.toRows)
private def box12266_12_gram65_run0 : Option (Grid 12) := box12266_12_gram65_run0Rows.map Grid.ofRows
private theorem box12266_12_gram65_run0_eq : (box12266_12_gram63_right.bind (run row12266Orientation.signs 4 0x6073704374966043)) = box12266_12_gram65_run0 := by decide +kernel

private theorem box12266_12_gram65_run : box12266_12_gram63_right.bind (run row12266Orientation.signs 4 0x6073704374966043) = box12266_12_gram65_run0 :=
  box12266_12_gram65_run0_eq

def box12266_12_gram65 : Tree 12 := .close 4 0x6073704374966043
private theorem box12266_12_gram65_checked : box12266_12_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram65_run (by decide +kernel)

def box12266_12_gram63 : Tree 12 := .split 3 0xa79474314031 4 6 (-72088758595504) box12266_12_gram64 box12266_12_gram65
private theorem box12266_12_gram63_checked : box12266_12_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram63_run box12266_12_gram63_left_eq box12266_12_gram63_right_eq box12266_12_gram64_checked box12266_12_gram65_checked

private def box12266_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram62_right.bind (run row12266Orientation.signs 4 0x3240421060434031))).map Grid.toRows)
private def box12266_12_gram66_run0 : Option (Grid 12) := box12266_12_gram66_run0Rows.map Grid.ofRows
private theorem box12266_12_gram66_run0_eq : (box12266_12_gram62_right.bind (run row12266Orientation.signs 4 0x3240421060434031)) = box12266_12_gram66_run0 := by decide +kernel

private theorem box12266_12_gram66_run : box12266_12_gram62_right.bind (run row12266Orientation.signs 4 0x3240421060434031) = box12266_12_gram66_run0 :=
  box12266_12_gram66_run0_eq

private def box12266_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram66_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box12266_12_gram66_left : Option (Grid 12) := box12266_12_gram66_leftRows.map Grid.ofRows
private theorem box12266_12_gram66_left_eq : splitChild? row12266Orientation.signs box12266_12_gram66_run0 0 0 4 6 (-72088758595504) false = box12266_12_gram66_left := by decide +kernel

private def box12266_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram66_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box12266_12_gram66_right : Option (Grid 12) := box12266_12_gram66_rightRows.map Grid.ofRows
private theorem box12266_12_gram66_right_eq : splitChild? row12266Orientation.signs box12266_12_gram66_run0 0 0 4 6 (-72088758595504) true = box12266_12_gram66_right := by decide +kernel

private def box12266_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram66_left.bind (run row12266Orientation.signs 3 0x324042102130))).map Grid.toRows)
private def box12266_12_gram67_run0 : Option (Grid 12) := box12266_12_gram67_run0Rows.map Grid.ofRows
private theorem box12266_12_gram67_run0_eq : (box12266_12_gram66_left.bind (run row12266Orientation.signs 3 0x324042102130)) = box12266_12_gram67_run0 := by decide +kernel

private theorem box12266_12_gram67_run : box12266_12_gram66_left.bind (run row12266Orientation.signs 3 0x324042102130) = box12266_12_gram67_run0 :=
  box12266_12_gram67_run0_eq

private def box12266_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram67_run0 0 0 3 6 (70861200318567) false).map Grid.toRows)
private def box12266_12_gram67_left : Option (Grid 12) := box12266_12_gram67_leftRows.map Grid.ofRows
private theorem box12266_12_gram67_left_eq : splitChild? row12266Orientation.signs box12266_12_gram67_run0 0 0 3 6 (70861200318567) false = box12266_12_gram67_left := by decide +kernel

private def box12266_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram67_run0 0 0 3 6 (70861200318567) true).map Grid.toRows)
private def box12266_12_gram67_right : Option (Grid 12) := box12266_12_gram67_rightRows.map Grid.ofRows
private theorem box12266_12_gram67_right_eq : splitChild? row12266Orientation.signs box12266_12_gram67_run0 0 0 3 6 (70861200318567) true = box12266_12_gram67_right := by decide +kernel

private def box12266_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram67_left.bind (run row12266Orientation.signs 2 0x43204263))).map Grid.toRows)
private def box12266_12_gram68_run0 : Option (Grid 12) := box12266_12_gram68_run0Rows.map Grid.ofRows
private theorem box12266_12_gram68_run0_eq : (box12266_12_gram67_left.bind (run row12266Orientation.signs 2 0x43204263)) = box12266_12_gram68_run0 := by decide +kernel

private theorem box12266_12_gram68_run : box12266_12_gram67_left.bind (run row12266Orientation.signs 2 0x43204263) = box12266_12_gram68_run0 :=
  box12266_12_gram68_run0_eq

def box12266_12_gram68 : Tree 12 := .close 2 0x43204263
private theorem box12266_12_gram68_checked : box12266_12_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram68_run (by decide +kernel)

private def box12266_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram67_right.bind (run row12266Orientation.signs 11 0x60426032423140314360634032406430432042636043))).map Grid.toRows)
private def box12266_12_gram69_run0 : Option (Grid 12) := box12266_12_gram69_run0Rows.map Grid.ofRows
private theorem box12266_12_gram69_run0_eq : (box12266_12_gram67_right.bind (run row12266Orientation.signs 11 0x60426032423140314360634032406430432042636043)) = box12266_12_gram69_run0 := by decide +kernel

private theorem box12266_12_gram69_run : box12266_12_gram67_right.bind (run row12266Orientation.signs 11 0x60426032423140314360634032406430432042636043) = box12266_12_gram69_run0 :=
  box12266_12_gram69_run0_eq

def box12266_12_gram69 : Tree 12 := .close 11 0x60426032423140314360634032406430432042636043
private theorem box12266_12_gram69_checked : box12266_12_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram69_run (by decide +kernel)

def box12266_12_gram67 : Tree 12 := .split 3 0x324042102130 3 6 (70861200318567) box12266_12_gram68 box12266_12_gram69
private theorem box12266_12_gram67_checked : box12266_12_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram67_run box12266_12_gram67_left_eq box12266_12_gram67_right_eq box12266_12_gram68_checked box12266_12_gram69_checked

private def box12266_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram66_right.bind (run row12266Orientation.signs 5 0x43104063604360326340))).map Grid.toRows)
private def box12266_12_gram70_run0 : Option (Grid 12) := box12266_12_gram70_run0Rows.map Grid.ofRows
private theorem box12266_12_gram70_run0_eq : (box12266_12_gram66_right.bind (run row12266Orientation.signs 5 0x43104063604360326340)) = box12266_12_gram70_run0 := by decide +kernel

private theorem box12266_12_gram70_run : box12266_12_gram66_right.bind (run row12266Orientation.signs 5 0x43104063604360326340) = box12266_12_gram70_run0 :=
  box12266_12_gram70_run0_eq

def box12266_12_gram70 : Tree 12 := .close 5 0x43104063604360326340
private theorem box12266_12_gram70_checked : box12266_12_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram70_run (by decide +kernel)

def box12266_12_gram66 : Tree 12 := .split 4 0x3240421060434031 4 6 (-72088758595504) box12266_12_gram67 box12266_12_gram70
private theorem box12266_12_gram66_checked : box12266_12_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram66_run box12266_12_gram66_left_eq box12266_12_gram66_right_eq box12266_12_gram67_checked box12266_12_gram70_checked

def box12266_12_gram62 : Tree 12 := .split 0 0x0 3 4 (72088758595503) box12266_12_gram63 box12266_12_gram66
private theorem box12266_12_gram62_checked : box12266_12_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram62_run box12266_12_gram62_left_eq box12266_12_gram62_right_eq box12266_12_gram63_checked box12266_12_gram66_checked

private def box12266_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram61_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_12_gram71_run0 : Option (Grid 12) := box12266_12_gram71_run0Rows.map Grid.ofRows
private theorem box12266_12_gram71_run0_eq : (box12266_12_gram61_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_12_gram71_run0 := by decide +kernel

private theorem box12266_12_gram71_run : box12266_12_gram61_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_12_gram71_run0 :=
  box12266_12_gram71_run0_eq

private def box12266_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram71_run0 0 0 3 4 (72088758595503) false).map Grid.toRows)
private def box12266_12_gram71_left : Option (Grid 12) := box12266_12_gram71_leftRows.map Grid.ofRows
private theorem box12266_12_gram71_left_eq : splitChild? row12266Orientation.signs box12266_12_gram71_run0 0 0 3 4 (72088758595503) false = box12266_12_gram71_left := by decide +kernel

private def box12266_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram71_run0 0 0 3 4 (72088758595503) true).map Grid.toRows)
private def box12266_12_gram71_right : Option (Grid 12) := box12266_12_gram71_rightRows.map Grid.ofRows
private theorem box12266_12_gram71_right_eq : splitChild? row12266Orientation.signs box12266_12_gram71_run0 0 0 3 4 (72088758595503) true = box12266_12_gram71_right := by decide +kernel

private def box12266_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram71_left.bind (run row12266Orientation.signs 20 0xa394936464a3a341a3766394a1946493a9439143639793a4a37691a4639793a4a376a794a3947431))).map Grid.toRows)
private def box12266_12_gram72_run0 : Option (Grid 12) := box12266_12_gram72_run0Rows.map Grid.ofRows
private theorem box12266_12_gram72_run0_eq : (box12266_12_gram71_left.bind (run row12266Orientation.signs 20 0xa394936464a3a341a3766394a1946493a9439143639793a4a37691a4639793a4a376a794a3947431)) = box12266_12_gram72_run0 := by decide +kernel

private theorem box12266_12_gram72_run : box12266_12_gram71_left.bind (run row12266Orientation.signs 20 0xa394936464a3a341a3766394a1946493a9439143639793a4a37691a4639793a4a376a794a3947431) = box12266_12_gram72_run0 :=
  box12266_12_gram72_run0_eq

def box12266_12_gram72 : Tree 12 := .close 20 0xa394936464a3a341a3766394a1946493a9439143639793a4a37691a4639793a4a376a794a3947431
private theorem box12266_12_gram72_checked : box12266_12_gram72.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram72_run (by decide +kernel)

private def box12266_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram71_right.bind (run row12266Orientation.signs 4 0x32404210a3944031))).map Grid.toRows)
private def box12266_12_gram73_run0 : Option (Grid 12) := box12266_12_gram73_run0Rows.map Grid.ofRows
private theorem box12266_12_gram73_run0_eq : (box12266_12_gram71_right.bind (run row12266Orientation.signs 4 0x32404210a3944031)) = box12266_12_gram73_run0 := by decide +kernel

private theorem box12266_12_gram73_run : box12266_12_gram71_right.bind (run row12266Orientation.signs 4 0x32404210a3944031) = box12266_12_gram73_run0 :=
  box12266_12_gram73_run0_eq

private def box12266_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram73_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box12266_12_gram73_left : Option (Grid 12) := box12266_12_gram73_leftRows.map Grid.ofRows
private theorem box12266_12_gram73_left_eq : splitChild? row12266Orientation.signs box12266_12_gram73_run0 0 0 4 6 (-72088758595504) false = box12266_12_gram73_left := by decide +kernel

private def box12266_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram73_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box12266_12_gram73_right : Option (Grid 12) := box12266_12_gram73_rightRows.map Grid.ofRows
private theorem box12266_12_gram73_right_eq : splitChild? row12266Orientation.signs box12266_12_gram73_run0 0 0 4 6 (-72088758595504) true = box12266_12_gram73_right := by decide +kernel

private def box12266_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram73_left.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a194a9642130))).map Grid.toRows)
private def box12266_12_gram74_run0 : Option (Grid 12) := box12266_12_gram74_run0Rows.map Grid.ofRows
private theorem box12266_12_gram74_run0_eq : (box12266_12_gram73_left.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a194a9642130)) = box12266_12_gram74_run0 := by decide +kernel

private theorem box12266_12_gram74_run : box12266_12_gram73_left.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a194a9642130) = box12266_12_gram74_run0 :=
  box12266_12_gram74_run0_eq

private def box12266_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram74_run0 0 0 3 6 (159407277986785) false).map Grid.toRows)
private def box12266_12_gram74_left : Option (Grid 12) := box12266_12_gram74_leftRows.map Grid.ofRows
private theorem box12266_12_gram74_left_eq : splitChild? row12266Orientation.signs box12266_12_gram74_run0 0 0 3 6 (159407277986785) false = box12266_12_gram74_left := by decide +kernel

private def box12266_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram74_run0 0 0 3 6 (159407277986785) true).map Grid.toRows)
private def box12266_12_gram74_right : Option (Grid 12) := box12266_12_gram74_rightRows.map Grid.ofRows
private theorem box12266_12_gram74_right_eq : splitChild? row12266Orientation.signs box12266_12_gram74_run0 0 0 3 6 (159407277986785) true = box12266_12_gram74_right := by decide +kernel

private def box12266_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram74_left.bind (run row12266Orientation.signs 32 0x70646473406270427261427021706130742042966194917460747263704370429271217032407420421074a691a472637043a732a13232402130742074a64296a3769276a3947263a732324093a64296a376927672637063))).map Grid.toRows)
private def box12266_12_gram75_run0 : Option (Grid 12) := box12266_12_gram75_run0Rows.map Grid.ofRows
private theorem box12266_12_gram75_run0_eq : (box12266_12_gram74_left.bind (run row12266Orientation.signs 32 0x70646473406270427261427021706130742042966194917460747263704370429271217032407420421074a691a472637043a732a13232402130742074a64296a3769276a3947263a732324093a64296a376927672637063)) = box12266_12_gram75_run0 := by decide +kernel

private def box12266_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram75_run0.bind (run row12266Orientation.signs 12 0x706464734062704272614270217061307420429661949174))).map Grid.toRows)
private def box12266_12_gram75_run32 : Option (Grid 12) := box12266_12_gram75_run32Rows.map Grid.ofRows
private theorem box12266_12_gram75_run32_eq : (box12266_12_gram75_run0.bind (run row12266Orientation.signs 12 0x706464734062704272614270217061307420429661949174)) = box12266_12_gram75_run32 := by decide +kernel

private theorem box12266_12_gram75_run : box12266_12_gram74_left.bind (run row12266Orientation.signs 44 0x70646473406270427261427021706130742042966194917460747263704370429271217032407420421074a691a472637043a732a13232402130742074a64296a3769276a3947263a732324093a64296a376927672637063) = box12266_12_gram75_run32 :=
  run_from_eq row12266Orientation.signs 32 12 0x70646473406270427261427021706130742042966194917460747263704370429271217032407420421074a691a472637043a732a13232402130742074a64296a3769276a3947263a732324093a64296a376927672637063 box12266_12_gram75_run0_eq (box12266_12_gram75_run32_eq)

def box12266_12_gram75 : Tree 12 := .close 44 0x70646473406270427261427021706130742042966194917460747263704370429271217032407420421074a691a472637043a732a13232402130742074a64296a3769276a3947263a732324093a64296a376927672637063
private theorem box12266_12_gram75_checked : box12266_12_gram75.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram75_run (by decide +kernel)

private def box12266_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram74_right.bind (run row12266Orientation.signs 11 0x40323241423140313240213043204296327692639362))).map Grid.toRows)
private def box12266_12_gram76_run0 : Option (Grid 12) := box12266_12_gram76_run0Rows.map Grid.ofRows
private theorem box12266_12_gram76_run0_eq : (box12266_12_gram74_right.bind (run row12266Orientation.signs 11 0x40323241423140313240213043204296327692639362)) = box12266_12_gram76_run0 := by decide +kernel

private theorem box12266_12_gram76_run : box12266_12_gram74_right.bind (run row12266Orientation.signs 11 0x40323241423140313240213043204296327692639362) = box12266_12_gram76_run0 :=
  box12266_12_gram76_run0_eq

def box12266_12_gram76 : Tree 12 := .close 11 0x40323241423140313240213043204296327692639362
private theorem box12266_12_gram76_checked : box12266_12_gram76.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram76_run (by decide +kernel)

def box12266_12_gram74 : Tree 12 := .split 11 0x32404210213032404210213032404210a194a9642130 3 6 (159407277986785) box12266_12_gram75 box12266_12_gram76
private theorem box12266_12_gram74_checked : box12266_12_gram74.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram74_run box12266_12_gram74_left_eq box12266_12_gram74_right_eq box12266_12_gram75_checked box12266_12_gram76_checked

private def box12266_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram73_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130))).map Grid.toRows)
private def box12266_12_gram77_run0 : Option (Grid 12) := box12266_12_gram77_run0Rows.map Grid.ofRows
private theorem box12266_12_gram77_run0_eq : (box12266_12_gram73_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130)) = box12266_12_gram77_run0 := by decide +kernel

private theorem box12266_12_gram77_run : box12266_12_gram73_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130) = box12266_12_gram77_run0 :=
  box12266_12_gram77_run0_eq

def box12266_12_gram77 : Tree 12 := .close 8 0x60426032423132402140421042a62130
private theorem box12266_12_gram77_checked : box12266_12_gram77.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram73_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram77_run (by decide +kernel)

def box12266_12_gram73 : Tree 12 := .split 4 0x32404210a3944031 4 6 (-72088758595504) box12266_12_gram74 box12266_12_gram77
private theorem box12266_12_gram73_checked : box12266_12_gram73.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram73_run box12266_12_gram73_left_eq box12266_12_gram73_right_eq box12266_12_gram74_checked box12266_12_gram77_checked

def box12266_12_gram71 : Tree 12 := .split 1 0x9376 3 4 (72088758595503) box12266_12_gram72 box12266_12_gram73
private theorem box12266_12_gram71_checked : box12266_12_gram71.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram71_run box12266_12_gram71_left_eq box12266_12_gram71_right_eq box12266_12_gram72_checked box12266_12_gram73_checked

def box12266_12_gram61 : Tree 12 := .split 3 0x42a67496a964 3 6 (115134239152676) box12266_12_gram62 box12266_12_gram71
theorem box12266_12_gram61_checked : box12266_12_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram61_run box12266_12_gram61_left_eq box12266_12_gram61_right_eq box12266_12_gram62_checked box12266_12_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
