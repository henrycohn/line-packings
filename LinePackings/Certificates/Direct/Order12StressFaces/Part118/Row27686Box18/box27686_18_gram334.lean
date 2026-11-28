module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram334_run : box27686_18_gram333_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram333_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram333_left

private def box27686_18_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram333_left 0 0 1 10 (158634443472094) false).map Grid.toRows)
private def box27686_18_gram334_left : Option (Grid 12) := box27686_18_gram334_leftRows.map Grid.ofRows
private theorem box27686_18_gram334_left_eq : splitChild? row27686Orientation.signs box27686_18_gram333_left 0 0 1 10 (158634443472094) false = box27686_18_gram334_left := by decide +kernel

private def box27686_18_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram333_left 0 0 1 10 (158634443472094) true).map Grid.toRows)
private def box27686_18_gram334_right : Option (Grid 12) := box27686_18_gram334_rightRows.map Grid.ofRows
private theorem box27686_18_gram334_right_eq : splitChild? row27686Orientation.signs box27686_18_gram333_left 0 0 1 10 (158634443472094) true = box27686_18_gram334_right := by decide +kernel

private theorem box27686_18_gram335_run : box27686_18_gram334_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram334_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram334_left

private def box27686_18_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram334_left 0 0 1 7 (-73937883096845) false).map Grid.toRows)
private def box27686_18_gram335_left : Option (Grid 12) := box27686_18_gram335_leftRows.map Grid.ofRows
private theorem box27686_18_gram335_left_eq : splitChild? row27686Orientation.signs box27686_18_gram334_left 0 0 1 7 (-73937883096845) false = box27686_18_gram335_left := by decide +kernel

private def box27686_18_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram334_left 0 0 1 7 (-73937883096845) true).map Grid.toRows)
private def box27686_18_gram335_right : Option (Grid 12) := box27686_18_gram335_rightRows.map Grid.ofRows
private theorem box27686_18_gram335_right_eq : splitChild? row27686Orientation.signs box27686_18_gram334_left 0 0 1 7 (-73937883096845) true = box27686_18_gram335_right := by decide +kernel

private def box27686_18_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram335_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram336_run0 : Option (Grid 12) := box27686_18_gram336_run0Rows.map Grid.ofRows
private theorem box27686_18_gram336_run0_eq : (box27686_18_gram335_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_18_gram336_run0 := by decide +kernel

private theorem box27686_18_gram336_run : box27686_18_gram335_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_18_gram336_run0 :=
  box27686_18_gram336_run0_eq

private def box27686_18_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_run0 0 0 1 10 (136970954515119) false).map Grid.toRows)
private def box27686_18_gram336_left : Option (Grid 12) := box27686_18_gram336_leftRows.map Grid.ofRows
private theorem box27686_18_gram336_left_eq : splitChild? row27686Orientation.signs box27686_18_gram336_run0 0 0 1 10 (136970954515119) false = box27686_18_gram336_left := by decide +kernel

private def box27686_18_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_run0 0 0 1 10 (136970954515119) true).map Grid.toRows)
private def box27686_18_gram336_right : Option (Grid 12) := box27686_18_gram336_rightRows.map Grid.ofRows
private theorem box27686_18_gram336_right_eq : splitChild? row27686Orientation.signs box27686_18_gram336_run0 0 0 1 10 (136970954515119) true = box27686_18_gram336_right := by decide +kernel

private theorem box27686_18_gram337_run : box27686_18_gram336_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram336_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram336_left

private def box27686_18_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_left 0 0 1 7 (-94622674327495) false).map Grid.toRows)
private def box27686_18_gram337_left : Option (Grid 12) := box27686_18_gram337_leftRows.map Grid.ofRows
private theorem box27686_18_gram337_left_eq : splitChild? row27686Orientation.signs box27686_18_gram336_left 0 0 1 7 (-94622674327495) false = box27686_18_gram337_left := by decide +kernel

private def box27686_18_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_left 0 0 1 7 (-94622674327495) true).map Grid.toRows)
private def box27686_18_gram337_right : Option (Grid 12) := box27686_18_gram337_rightRows.map Grid.ofRows
private theorem box27686_18_gram337_right_eq : splitChild? row27686Orientation.signs box27686_18_gram336_left 0 0 1 7 (-94622674327495) true = box27686_18_gram337_right := by decide +kernel

private def box27686_18_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram337_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_18_gram338_run0 : Option (Grid 12) := box27686_18_gram338_run0Rows.map Grid.ofRows
private theorem box27686_18_gram338_run0_eq : (box27686_18_gram337_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_18_gram338_run0 := by decide +kernel

private theorem box27686_18_gram338_run : box27686_18_gram337_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_18_gram338_run0 :=
  box27686_18_gram338_run0_eq

def box27686_18_gram338 : Tree 12 := .close 3 0x714343717341
private theorem box27686_18_gram338_checked : box27686_18_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram338_run (by decide +kernel)

private def box27686_18_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram337_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_18_gram339_run0 : Option (Grid 12) := box27686_18_gram339_run0Rows.map Grid.ofRows
private theorem box27686_18_gram339_run0_eq : (box27686_18_gram337_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_18_gram339_run0 := by decide +kernel

private theorem box27686_18_gram339_run : box27686_18_gram337_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_18_gram339_run0 :=
  box27686_18_gram339_run0_eq

def box27686_18_gram339 : Tree 12 := .close 3 0x317443717341
private theorem box27686_18_gram339_checked : box27686_18_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram339_run (by decide +kernel)

def box27686_18_gram337 : Tree 12 := .split 0 0x0 1 7 (-94622674327495) box27686_18_gram338 box27686_18_gram339
private theorem box27686_18_gram337_checked : box27686_18_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram337_run box27686_18_gram337_left_eq box27686_18_gram337_right_eq box27686_18_gram338_checked box27686_18_gram339_checked

private theorem box27686_18_gram340_run : box27686_18_gram336_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram336_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram336_right

private def box27686_18_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_right 0 0 1 7 (-94622674327495) false).map Grid.toRows)
private def box27686_18_gram340_left : Option (Grid 12) := box27686_18_gram340_leftRows.map Grid.ofRows
private theorem box27686_18_gram340_left_eq : splitChild? row27686Orientation.signs box27686_18_gram336_right 0 0 1 7 (-94622674327495) false = box27686_18_gram340_left := by decide +kernel

private def box27686_18_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram336_right 0 0 1 7 (-94622674327495) true).map Grid.toRows)
private def box27686_18_gram340_right : Option (Grid 12) := box27686_18_gram340_rightRows.map Grid.ofRows
private theorem box27686_18_gram340_right_eq : splitChild? row27686Orientation.signs box27686_18_gram336_right 0 0 1 7 (-94622674327495) true = box27686_18_gram340_right := by decide +kernel

private def box27686_18_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram340_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_18_gram341_run0 : Option (Grid 12) := box27686_18_gram341_run0Rows.map Grid.ofRows
private theorem box27686_18_gram341_run0_eq : (box27686_18_gram340_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_18_gram341_run0 := by decide +kernel

private theorem box27686_18_gram341_run : box27686_18_gram340_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_18_gram341_run0 :=
  box27686_18_gram341_run0_eq

def box27686_18_gram341 : Tree 12 := .close 3 0x714343717341
private theorem box27686_18_gram341_checked : box27686_18_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram341_run (by decide +kernel)

private def box27686_18_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram340_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_18_gram342_run0 : Option (Grid 12) := box27686_18_gram342_run0Rows.map Grid.ofRows
private theorem box27686_18_gram342_run0_eq : (box27686_18_gram340_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_18_gram342_run0 := by decide +kernel

private theorem box27686_18_gram342_run : box27686_18_gram340_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_18_gram342_run0 :=
  box27686_18_gram342_run0_eq

def box27686_18_gram342 : Tree 12 := .close 3 0x317443717341
private theorem box27686_18_gram342_checked : box27686_18_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram340_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram342_run (by decide +kernel)

def box27686_18_gram340 : Tree 12 := .split 0 0x0 1 7 (-94622674327495) box27686_18_gram341 box27686_18_gram342
private theorem box27686_18_gram340_checked : box27686_18_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram340_run box27686_18_gram340_left_eq box27686_18_gram340_right_eq box27686_18_gram341_checked box27686_18_gram342_checked

def box27686_18_gram336 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (136970954515119) box27686_18_gram337 box27686_18_gram340
private theorem box27686_18_gram336_checked : box27686_18_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram336_run box27686_18_gram336_left_eq box27686_18_gram336_right_eq box27686_18_gram337_checked box27686_18_gram340_checked

private def box27686_18_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram335_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031))).map Grid.toRows)
private def box27686_18_gram343_run0 : Option (Grid 12) := box27686_18_gram343_run0Rows.map Grid.ofRows
private theorem box27686_18_gram343_run0_eq : (box27686_18_gram335_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031)) = box27686_18_gram343_run0 := by decide +kernel

private theorem box27686_18_gram343_run : box27686_18_gram335_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031) = box27686_18_gram343_run0 :=
  box27686_18_gram343_run0_eq

private def box27686_18_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram343_run0 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram343_left : Option (Grid 12) := box27686_18_gram343_leftRows.map Grid.ofRows
private theorem box27686_18_gram343_left_eq : splitChild? row27686Orientation.signs box27686_18_gram343_run0 0 0 3 7 (-54697365799326) false = box27686_18_gram343_left := by decide +kernel

private def box27686_18_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram343_run0 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram343_right : Option (Grid 12) := box27686_18_gram343_rightRows.map Grid.ofRows
private theorem box27686_18_gram343_right_eq : splitChild? row27686Orientation.signs box27686_18_gram343_run0 0 0 3 7 (-54697365799326) true = box27686_18_gram343_right := by decide +kernel

private def box27686_18_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram343_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_18_gram344_run0 : Option (Grid 12) := box27686_18_gram344_run0Rows.map Grid.ofRows
private theorem box27686_18_gram344_run0_eq : (box27686_18_gram343_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_18_gram344_run0 := by decide +kernel

private theorem box27686_18_gram344_run : box27686_18_gram343_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_18_gram344_run0 :=
  box27686_18_gram344_run0_eq

def box27686_18_gram344 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_18_gram344_checked : box27686_18_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram344_run (by decide +kernel)

private def box27686_18_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram343_right.bind (run row27686Orientation.signs 16 0x317471324371732121303210217371322130321021732130321043a721733270))).map Grid.toRows)
private def box27686_18_gram345_run0 : Option (Grid 12) := box27686_18_gram345_run0Rows.map Grid.ofRows
private theorem box27686_18_gram345_run0_eq : (box27686_18_gram343_right.bind (run row27686Orientation.signs 16 0x317471324371732121303210217371322130321021732130321043a721733270)) = box27686_18_gram345_run0 := by decide +kernel

private theorem box27686_18_gram345_run : box27686_18_gram343_right.bind (run row27686Orientation.signs 16 0x317471324371732121303210217371322130321021732130321043a721733270) = box27686_18_gram345_run0 :=
  box27686_18_gram345_run0_eq

def box27686_18_gram345 : Tree 12 := .close 16 0x317471324371732121303210217371322130321021732130321043a721733270
private theorem box27686_18_gram345_checked : box27686_18_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram345_run (by decide +kernel)

def box27686_18_gram343 : Tree 12 := .split 6 0x213070323270a471a3717031 3 7 (-54697365799326) box27686_18_gram344 box27686_18_gram345
private theorem box27686_18_gram343_checked : box27686_18_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram343_run box27686_18_gram343_left_eq box27686_18_gram343_right_eq box27686_18_gram344_checked box27686_18_gram345_checked

def box27686_18_gram335 : Tree 12 := .split 0 0x0 1 7 (-73937883096845) box27686_18_gram336 box27686_18_gram343
private theorem box27686_18_gram335_checked : box27686_18_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram335_run box27686_18_gram335_left_eq box27686_18_gram335_right_eq box27686_18_gram336_checked box27686_18_gram343_checked

private def box27686_18_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram334_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371))).map Grid.toRows)
private def box27686_18_gram346_run0 : Option (Grid 12) := box27686_18_gram346_run0Rows.map Grid.ofRows
private theorem box27686_18_gram346_run0_eq : (box27686_18_gram334_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371)) = box27686_18_gram346_run0 := by decide +kernel

private theorem box27686_18_gram346_run : box27686_18_gram334_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371) = box27686_18_gram346_run0 :=
  box27686_18_gram346_run0_eq

def box27686_18_gram346 : Tree 12 := .close 8 0x7341437575a371a354a173a1a471a371
private theorem box27686_18_gram346_checked : box27686_18_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram334_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram346_run (by decide +kernel)

def box27686_18_gram334 : Tree 12 := .split 0 0x0 1 10 (158634443472094) box27686_18_gram335 box27686_18_gram346
theorem box27686_18_gram334_checked : box27686_18_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram333_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram334_run box27686_18_gram334_left_eq box27686_18_gram334_right_eq box27686_18_gram335_checked box27686_18_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
