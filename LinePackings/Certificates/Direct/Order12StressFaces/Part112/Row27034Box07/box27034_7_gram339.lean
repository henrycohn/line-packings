module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_7_gram339_run : box27034_7_gram338_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram338_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram338_left

private def box27034_7_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram338_left 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box27034_7_gram339_left : Option (Grid 12) := box27034_7_gram339_leftRows.map Grid.ofRows
private theorem box27034_7_gram339_left_eq : splitChild? row27034Orientation.signs box27034_7_gram338_left 0 0 4 6 (-113944985933378) false = box27034_7_gram339_left := by decide +kernel

private def box27034_7_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram338_left 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box27034_7_gram339_right : Option (Grid 12) := box27034_7_gram339_rightRows.map Grid.ofRows
private theorem box27034_7_gram339_right_eq : splitChild? row27034Orientation.signs box27034_7_gram338_left 0 0 4 6 (-113944985933378) true = box27034_7_gram339_right := by decide +kernel

private def box27034_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram339_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_7_gram340_run0 : Option (Grid 12) := box27034_7_gram340_run0Rows.map Grid.ofRows
private theorem box27034_7_gram340_run0_eq : (box27034_7_gram339_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_7_gram340_run0 := by decide +kernel

private theorem box27034_7_gram340_run : box27034_7_gram339_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_7_gram340_run0 :=
  box27034_7_gram340_run0_eq

private def box27034_7_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram340_run0 0 0 0 11 (159543174838146) false).map Grid.toRows)
private def box27034_7_gram340_left : Option (Grid 12) := box27034_7_gram340_leftRows.map Grid.ofRows
private theorem box27034_7_gram340_left_eq : splitChild? row27034Orientation.signs box27034_7_gram340_run0 0 0 0 11 (159543174838146) false = box27034_7_gram340_left := by decide +kernel

private def box27034_7_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram340_run0 0 0 0 11 (159543174838146) true).map Grid.toRows)
private def box27034_7_gram340_right : Option (Grid 12) := box27034_7_gram340_rightRows.map Grid.ofRows
private theorem box27034_7_gram340_right_eq : splitChild? row27034Orientation.signs box27034_7_gram340_run0 0 0 0 11 (159543174838146) true = box27034_7_gram340_right := by decide +kernel

private theorem box27034_7_gram341_run : box27034_7_gram340_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram340_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram340_left

private def box27034_7_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram340_left 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram341_left : Option (Grid 12) := box27034_7_gram341_leftRows.map Grid.ofRows
private theorem box27034_7_gram341_left_eq : splitChild? row27034Orientation.signs box27034_7_gram340_left 0 0 0 6 (67545793703079) false = box27034_7_gram341_left := by decide +kernel

private def box27034_7_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram340_left 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram341_right : Option (Grid 12) := box27034_7_gram341_rightRows.map Grid.ofRows
private theorem box27034_7_gram341_right_eq : splitChild? row27034Orientation.signs box27034_7_gram340_left 0 0 0 6 (67545793703079) true = box27034_7_gram341_right := by decide +kernel

private theorem box27034_7_gram342_run : box27034_7_gram341_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram341_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram341_left

private def box27034_7_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram341_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram342_left : Option (Grid 12) := box27034_7_gram342_leftRows.map Grid.ofRows
private theorem box27034_7_gram342_left_eq : splitChild? row27034Orientation.signs box27034_7_gram341_left 0 0 4 6 (-160344178163677) false = box27034_7_gram342_left := by decide +kernel

private def box27034_7_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram341_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram342_right : Option (Grid 12) := box27034_7_gram342_rightRows.map Grid.ofRows
private theorem box27034_7_gram342_right_eq : splitChild? row27034Orientation.signs box27034_7_gram341_left 0 0 4 6 (-160344178163677) true = box27034_7_gram342_right := by decide +kernel

private def box27034_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram342_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_7_gram343_run0 : Option (Grid 12) := box27034_7_gram343_run0Rows.map Grid.ofRows
private theorem box27034_7_gram343_run0_eq : (box27034_7_gram342_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_7_gram343_run0 := by decide +kernel

private theorem box27034_7_gram343_run : box27034_7_gram342_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_7_gram343_run0 :=
  box27034_7_gram343_run0_eq

private def box27034_7_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram343_run0 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram343_left : Option (Grid 12) := box27034_7_gram343_leftRows.map Grid.ofRows
private theorem box27034_7_gram343_left_eq : splitChild? row27034Orientation.signs box27034_7_gram343_run0 0 0 0 11 (135943077060231) false = box27034_7_gram343_left := by decide +kernel

private def box27034_7_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram343_run0 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram343_right : Option (Grid 12) := box27034_7_gram343_rightRows.map Grid.ofRows
private theorem box27034_7_gram343_right_eq : splitChild? row27034Orientation.signs box27034_7_gram343_run0 0 0 0 11 (135943077060231) true = box27034_7_gram343_right := by decide +kernel

private def box27034_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram343_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_7_gram344_run0 : Option (Grid 12) := box27034_7_gram344_run0Rows.map Grid.ofRows
private theorem box27034_7_gram344_run0_eq : (box27034_7_gram343_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_7_gram344_run0 := by decide +kernel

private theorem box27034_7_gram344_run : box27034_7_gram343_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_7_gram344_run0 :=
  box27034_7_gram344_run0_eq

private def box27034_7_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram344_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram344_left : Option (Grid 12) := box27034_7_gram344_leftRows.map Grid.ofRows
private theorem box27034_7_gram344_left_eq : splitChild? row27034Orientation.signs box27034_7_gram344_run0 0 0 0 6 (44346197587929) false = box27034_7_gram344_left := by decide +kernel

private def box27034_7_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram344_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram344_right : Option (Grid 12) := box27034_7_gram344_rightRows.map Grid.ofRows
private theorem box27034_7_gram344_right_eq : splitChild? row27034Orientation.signs box27034_7_gram344_run0 0 0 0 6 (44346197587929) true = box27034_7_gram344_right := by decide +kernel

private def box27034_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram344_left.bind (run row27034Orientation.signs 9 0x65b050b69043906265b092b69364b2606340))).map Grid.toRows)
private def box27034_7_gram345_run0 : Option (Grid 12) := box27034_7_gram345_run0Rows.map Grid.ofRows
private theorem box27034_7_gram345_run0_eq : (box27034_7_gram344_left.bind (run row27034Orientation.signs 9 0x65b050b69043906265b092b69364b2606340)) = box27034_7_gram345_run0 := by decide +kernel

private theorem box27034_7_gram345_run : box27034_7_gram344_left.bind (run row27034Orientation.signs 9 0x65b050b69043906265b092b69364b2606340) = box27034_7_gram345_run0 :=
  box27034_7_gram345_run0_eq

private def box27034_7_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram345_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram345_left : Option (Grid 12) := box27034_7_gram345_leftRows.map Grid.ofRows
private theorem box27034_7_gram345_left_eq : splitChild? row27034Orientation.signs box27034_7_gram345_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram345_left := by decide +kernel

private def box27034_7_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram345_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram345_right : Option (Grid 12) := box27034_7_gram345_rightRows.map Grid.ofRows
private theorem box27034_7_gram345_right_eq : splitChild? row27034Orientation.signs box27034_7_gram345_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram345_right := by decide +kernel

private def box27034_7_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram345_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_7_gram346_run0 : Option (Grid 12) := box27034_7_gram346_run0Rows.map Grid.ofRows
private theorem box27034_7_gram346_run0_eq : (box27034_7_gram345_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_7_gram346_run0 := by decide +kernel

private theorem box27034_7_gram346_run : box27034_7_gram345_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_7_gram346_run0 :=
  box27034_7_gram346_run0_eq

def box27034_7_gram346 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_7_gram346_checked : box27034_7_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram345_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram346_run (by decide +kernel)

private def box27034_7_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram345_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460))).map Grid.toRows)
private def box27034_7_gram347_run0 : Option (Grid 12) := box27034_7_gram347_run0Rows.map Grid.ofRows
private theorem box27034_7_gram347_run0_eq : (box27034_7_gram345_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460)) = box27034_7_gram347_run0 := by decide +kernel

private theorem box27034_7_gram347_run : box27034_7_gram345_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460) = box27034_7_gram347_run0 :=
  box27034_7_gram347_run0_eq

def box27034_7_gram347 : Tree 12 := .close 5 0x6054504154b0b4605460
private theorem box27034_7_gram347_checked : box27034_7_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram345_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram347_run (by decide +kernel)

def box27034_7_gram345 : Tree 12 := .split 9 0x65b050b69043906265b092b69364b2606340 4 6 (-183543774278827) box27034_7_gram346 box27034_7_gram347
private theorem box27034_7_gram345_checked : box27034_7_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram344_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram345_run box27034_7_gram345_left_eq box27034_7_gram345_right_eq box27034_7_gram346_checked box27034_7_gram347_checked

private def box27034_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram344_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b050b665b042b6b260))).map Grid.toRows)
private def box27034_7_gram348_run0 : Option (Grid 12) := box27034_7_gram348_run0Rows.map Grid.ofRows
private theorem box27034_7_gram348_run0_eq : (box27034_7_gram344_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b050b665b042b6b260)) = box27034_7_gram348_run0 := by decide +kernel

private theorem box27034_7_gram348_run : box27034_7_gram344_right.bind (run row27034Orientation.signs 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b050b665b042b6b260) = box27034_7_gram348_run0 :=
  box27034_7_gram348_run0_eq

private def box27034_7_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram348_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram348_left : Option (Grid 12) := box27034_7_gram348_leftRows.map Grid.ofRows
private theorem box27034_7_gram348_left_eq : splitChild? row27034Orientation.signs box27034_7_gram348_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram348_left := by decide +kernel

private def box27034_7_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram348_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram348_right : Option (Grid 12) := box27034_7_gram348_rightRows.map Grid.ofRows
private theorem box27034_7_gram348_right_eq : splitChild? row27034Orientation.signs box27034_7_gram348_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram348_right := by decide +kernel

private def box27034_7_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram348_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_7_gram349_run0 : Option (Grid 12) := box27034_7_gram349_run0Rows.map Grid.ofRows
private theorem box27034_7_gram349_run0_eq : (box27034_7_gram348_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210)) = box27034_7_gram349_run0 := by decide +kernel

private theorem box27034_7_gram349_run : box27034_7_gram348_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210) = box27034_7_gram349_run0 :=
  box27034_7_gram349_run0_eq

def box27034_7_gram349 : Tree 12 := .close 13 0x403232414231426032606340214042b6b4966394423121b03210
private theorem box27034_7_gram349_checked : box27034_7_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram348_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram349_run (by decide +kernel)

private def box27034_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram348_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_7_gram350_run0 : Option (Grid 12) := box27034_7_gram350_run0Rows.map Grid.ofRows
private theorem box27034_7_gram350_run0_eq : (box27034_7_gram348_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_7_gram350_run0 := by decide +kernel

private theorem box27034_7_gram350_run : box27034_7_gram348_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_7_gram350_run0 :=
  box27034_7_gram350_run0_eq

def box27034_7_gram350 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_7_gram350_checked : box27034_7_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram348_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram350_run (by decide +kernel)

def box27034_7_gram348 : Tree 12 := .split 22 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b050b665b042b6b260 4 6 (-183543774278827) box27034_7_gram349 box27034_7_gram350
private theorem box27034_7_gram348_checked : box27034_7_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram348_run box27034_7_gram348_left_eq box27034_7_gram348_right_eq box27034_7_gram349_checked box27034_7_gram350_checked

def box27034_7_gram344 : Tree 12 := .split 1 0xb310 0 6 (44346197587929) box27034_7_gram345 box27034_7_gram348
private theorem box27034_7_gram344_checked : box27034_7_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram344_run box27034_7_gram344_left_eq box27034_7_gram344_right_eq box27034_7_gram345_checked box27034_7_gram348_checked

private def box27034_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram343_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_7_gram351_run0 : Option (Grid 12) := box27034_7_gram351_run0Rows.map Grid.ofRows
private theorem box27034_7_gram351_run0_eq : (box27034_7_gram343_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_7_gram351_run0 := by decide +kernel

private theorem box27034_7_gram351_run : box27034_7_gram343_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_7_gram351_run0 :=
  box27034_7_gram351_run0_eq

private def box27034_7_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram351_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram351_left : Option (Grid 12) := box27034_7_gram351_leftRows.map Grid.ofRows
private theorem box27034_7_gram351_left_eq : splitChild? row27034Orientation.signs box27034_7_gram351_run0 0 0 0 6 (44346197587929) false = box27034_7_gram351_left := by decide +kernel

private def box27034_7_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram351_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram351_right : Option (Grid 12) := box27034_7_gram351_rightRows.map Grid.ofRows
private theorem box27034_7_gram351_right_eq : splitChild? row27034Orientation.signs box27034_7_gram351_run0 0 0 0 6 (44346197587929) true = box27034_7_gram351_right := by decide +kernel

private def box27034_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram351_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_7_gram352_run0 : Option (Grid 12) := box27034_7_gram352_run0Rows.map Grid.ofRows
private theorem box27034_7_gram352_run0_eq : (box27034_7_gram351_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_7_gram352_run0 := by decide +kernel

private theorem box27034_7_gram352_run : box27034_7_gram351_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_7_gram352_run0 :=
  box27034_7_gram352_run0_eq

private def box27034_7_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram352_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram352_left : Option (Grid 12) := box27034_7_gram352_leftRows.map Grid.ofRows
private theorem box27034_7_gram352_left_eq : splitChild? row27034Orientation.signs box27034_7_gram352_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram352_left := by decide +kernel

private def box27034_7_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram352_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram352_right : Option (Grid 12) := box27034_7_gram352_rightRows.map Grid.ofRows
private theorem box27034_7_gram352_right_eq : splitChild? row27034Orientation.signs box27034_7_gram352_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram352_right := by decide +kernel

private def box27034_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram352_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_7_gram353_run0 : Option (Grid 12) := box27034_7_gram353_run0Rows.map Grid.ofRows
private theorem box27034_7_gram353_run0_eq : (box27034_7_gram352_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_7_gram353_run0 := by decide +kernel

private theorem box27034_7_gram353_run : box27034_7_gram352_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_7_gram353_run0 :=
  box27034_7_gram353_run0_eq

def box27034_7_gram353 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_7_gram353_checked : box27034_7_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram352_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram353_run (by decide +kernel)

private def box27034_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram352_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_7_gram354_run0 : Option (Grid 12) := box27034_7_gram354_run0Rows.map Grid.ofRows
private theorem box27034_7_gram354_run0_eq : (box27034_7_gram352_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_7_gram354_run0 := by decide +kernel

private theorem box27034_7_gram354_run : box27034_7_gram352_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_7_gram354_run0 :=
  box27034_7_gram354_run0_eq

def box27034_7_gram354 : Tree 12 := .close 2 0xb364b460
private theorem box27034_7_gram354_checked : box27034_7_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram352_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram354_run (by decide +kernel)

def box27034_7_gram352 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-183543774278827) box27034_7_gram353 box27034_7_gram354
private theorem box27034_7_gram352_checked : box27034_7_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram351_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram352_run box27034_7_gram352_left_eq box27034_7_gram352_right_eq box27034_7_gram353_checked box27034_7_gram354_checked

private theorem box27034_7_gram355_run : box27034_7_gram351_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram351_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram351_right

private def box27034_7_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram351_right 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram355_left : Option (Grid 12) := box27034_7_gram355_leftRows.map Grid.ofRows
private theorem box27034_7_gram355_left_eq : splitChild? row27034Orientation.signs box27034_7_gram351_right 0 0 4 6 (-183543774278827) false = box27034_7_gram355_left := by decide +kernel

private def box27034_7_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram351_right 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram355_right : Option (Grid 12) := box27034_7_gram355_rightRows.map Grid.ofRows
private theorem box27034_7_gram355_right_eq : splitChild? row27034Orientation.signs box27034_7_gram351_right 0 0 4 6 (-183543774278827) true = box27034_7_gram355_right := by decide +kernel

private def box27034_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram355_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_7_gram356_run0 : Option (Grid 12) := box27034_7_gram356_run0Rows.map Grid.ofRows
private theorem box27034_7_gram356_run0_eq : (box27034_7_gram355_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_7_gram356_run0 := by decide +kernel

private theorem box27034_7_gram356_run : box27034_7_gram355_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_7_gram356_run0 :=
  box27034_7_gram356_run0_eq

def box27034_7_gram356 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_7_gram356_checked : box27034_7_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram355_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram356_run (by decide +kernel)

private def box27034_7_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram355_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_7_gram357_run0 : Option (Grid 12) := box27034_7_gram357_run0Rows.map Grid.ofRows
private theorem box27034_7_gram357_run0_eq : (box27034_7_gram355_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_7_gram357_run0 := by decide +kernel

private theorem box27034_7_gram357_run : box27034_7_gram355_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_7_gram357_run0 :=
  box27034_7_gram357_run0_eq

def box27034_7_gram357 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_7_gram357_checked : box27034_7_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram355_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram357_run (by decide +kernel)

def box27034_7_gram355 : Tree 12 := .split 0 0x0 4 6 (-183543774278827) box27034_7_gram356 box27034_7_gram357
private theorem box27034_7_gram355_checked : box27034_7_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram351_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram355_run box27034_7_gram355_left_eq box27034_7_gram355_right_eq box27034_7_gram356_checked box27034_7_gram357_checked

def box27034_7_gram351 : Tree 12 := .split 1 0xb310 0 6 (44346197587929) box27034_7_gram352 box27034_7_gram355
private theorem box27034_7_gram351_checked : box27034_7_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram351_run box27034_7_gram351_left_eq box27034_7_gram351_right_eq box27034_7_gram352_checked box27034_7_gram355_checked

def box27034_7_gram343 : Tree 12 := .split 2 0xb4966394 0 11 (135943077060231) box27034_7_gram344 box27034_7_gram351
private theorem box27034_7_gram343_checked : box27034_7_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram342_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram343_run box27034_7_gram343_left_eq box27034_7_gram343_right_eq box27034_7_gram344_checked box27034_7_gram351_checked

private theorem box27034_7_gram358_run : box27034_7_gram342_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram342_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram342_right

private def box27034_7_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram342_right 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram358_left : Option (Grid 12) := box27034_7_gram358_leftRows.map Grid.ofRows
private theorem box27034_7_gram358_left_eq : splitChild? row27034Orientation.signs box27034_7_gram342_right 0 0 0 11 (135943077060231) false = box27034_7_gram358_left := by decide +kernel

private def box27034_7_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram342_right 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram358_right : Option (Grid 12) := box27034_7_gram358_rightRows.map Grid.ofRows
private theorem box27034_7_gram358_right_eq : splitChild? row27034Orientation.signs box27034_7_gram342_right 0 0 0 11 (135943077060231) true = box27034_7_gram358_right := by decide +kernel

private def box27034_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram358_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_7_gram359_run0 : Option (Grid 12) := box27034_7_gram359_run0Rows.map Grid.ofRows
private theorem box27034_7_gram359_run0_eq : (box27034_7_gram358_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_7_gram359_run0 := by decide +kernel

private theorem box27034_7_gram359_run : box27034_7_gram358_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_7_gram359_run0 :=
  box27034_7_gram359_run0_eq

private def box27034_7_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram359_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram359_left : Option (Grid 12) := box27034_7_gram359_leftRows.map Grid.ofRows
private theorem box27034_7_gram359_left_eq : splitChild? row27034Orientation.signs box27034_7_gram359_run0 0 0 0 6 (44346197587929) false = box27034_7_gram359_left := by decide +kernel

private def box27034_7_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram359_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram359_right : Option (Grid 12) := box27034_7_gram359_rightRows.map Grid.ofRows
private theorem box27034_7_gram359_right_eq : splitChild? row27034Orientation.signs box27034_7_gram359_run0 0 0 0 6 (44346197587929) true = box27034_7_gram359_right := by decide +kernel

private def box27034_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram359_left.bind (run row27034Orientation.signs 13 0x6054504165b054b0b4605460b41050b6b16561b0b16565b061b0))).map Grid.toRows)
private def box27034_7_gram360_run0 : Option (Grid 12) := box27034_7_gram360_run0Rows.map Grid.ofRows
private theorem box27034_7_gram360_run0_eq : (box27034_7_gram359_left.bind (run row27034Orientation.signs 13 0x6054504165b054b0b4605460b41050b6b16561b0b16565b061b0)) = box27034_7_gram360_run0 := by decide +kernel

private theorem box27034_7_gram360_run : box27034_7_gram359_left.bind (run row27034Orientation.signs 13 0x6054504165b054b0b4605460b41050b6b16561b0b16565b061b0) = box27034_7_gram360_run0 :=
  box27034_7_gram360_run0_eq

def box27034_7_gram360 : Tree 12 := .close 13 0x6054504165b054b0b4605460b41050b6b16561b0b16565b061b0
private theorem box27034_7_gram360_checked : box27034_7_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram360_run (by decide +kernel)

private def box27034_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram359_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260))).map Grid.toRows)
private def box27034_7_gram361_run0 : Option (Grid 12) := box27034_7_gram361_run0Rows.map Grid.ofRows
private theorem box27034_7_gram361_run0_eq : (box27034_7_gram359_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260)) = box27034_7_gram361_run0 := by decide +kernel

private theorem box27034_7_gram361_run : box27034_7_gram359_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260) = box27034_7_gram361_run0 :=
  box27034_7_gram361_run0_eq

def box27034_7_gram361 : Tree 12 := .close 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260
private theorem box27034_7_gram361_checked : box27034_7_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram361_run (by decide +kernel)

def box27034_7_gram359 : Tree 12 := .split 2 0xb430b130 0 6 (44346197587929) box27034_7_gram360 box27034_7_gram361
private theorem box27034_7_gram359_checked : box27034_7_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram358_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram359_run box27034_7_gram359_left_eq box27034_7_gram359_right_eq box27034_7_gram360_checked box27034_7_gram361_checked

private def box27034_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram358_right.bind (run row27034Orientation.signs 11 0x3240423032103241423121b0b14042b6b460b260b430))).map Grid.toRows)
private def box27034_7_gram362_run0 : Option (Grid 12) := box27034_7_gram362_run0Rows.map Grid.ofRows
private theorem box27034_7_gram362_run0_eq : (box27034_7_gram358_right.bind (run row27034Orientation.signs 11 0x3240423032103241423121b0b14042b6b460b260b430)) = box27034_7_gram362_run0 := by decide +kernel

private theorem box27034_7_gram362_run : box27034_7_gram358_right.bind (run row27034Orientation.signs 11 0x3240423032103241423121b0b14042b6b460b260b430) = box27034_7_gram362_run0 :=
  box27034_7_gram362_run0_eq

def box27034_7_gram362 : Tree 12 := .close 11 0x3240423032103241423121b0b14042b6b460b260b430
private theorem box27034_7_gram362_checked : box27034_7_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram362_run (by decide +kernel)

def box27034_7_gram358 : Tree 12 := .split 0 0x0 0 11 (135943077060231) box27034_7_gram359 box27034_7_gram362
private theorem box27034_7_gram358_checked : box27034_7_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram342_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram358_run box27034_7_gram358_left_eq box27034_7_gram358_right_eq box27034_7_gram359_checked box27034_7_gram362_checked

def box27034_7_gram342 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram343 box27034_7_gram358
private theorem box27034_7_gram342_checked : box27034_7_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram341_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram342_run box27034_7_gram342_left_eq box27034_7_gram342_right_eq box27034_7_gram343_checked box27034_7_gram358_checked

private theorem box27034_7_gram363_run : box27034_7_gram341_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram341_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram341_right

private def box27034_7_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram341_right 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram363_left : Option (Grid 12) := box27034_7_gram363_leftRows.map Grid.ofRows
private theorem box27034_7_gram363_left_eq : splitChild? row27034Orientation.signs box27034_7_gram341_right 0 0 4 6 (-160344178163677) false = box27034_7_gram363_left := by decide +kernel

private def box27034_7_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram341_right 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram363_right : Option (Grid 12) := box27034_7_gram363_rightRows.map Grid.ofRows
private theorem box27034_7_gram363_right_eq : splitChild? row27034Orientation.signs box27034_7_gram341_right 0 0 4 6 (-160344178163677) true = box27034_7_gram363_right := by decide +kernel

private def box27034_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram363_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_7_gram364_run0 : Option (Grid 12) := box27034_7_gram364_run0Rows.map Grid.ofRows
private theorem box27034_7_gram364_run0_eq : (box27034_7_gram363_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_7_gram364_run0 := by decide +kernel

private theorem box27034_7_gram364_run : box27034_7_gram363_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_7_gram364_run0 :=
  box27034_7_gram364_run0_eq

private def box27034_7_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram364_run0 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram364_left : Option (Grid 12) := box27034_7_gram364_leftRows.map Grid.ofRows
private theorem box27034_7_gram364_left_eq : splitChild? row27034Orientation.signs box27034_7_gram364_run0 0 0 0 11 (135943077060231) false = box27034_7_gram364_left := by decide +kernel

private def box27034_7_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram364_run0 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram364_right : Option (Grid 12) := box27034_7_gram364_rightRows.map Grid.ofRows
private theorem box27034_7_gram364_right_eq : splitChild? row27034Orientation.signs box27034_7_gram364_run0 0 0 0 11 (135943077060231) true = box27034_7_gram364_right := by decide +kernel

private def box27034_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram364_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_7_gram365_run0 : Option (Grid 12) := box27034_7_gram365_run0Rows.map Grid.ofRows
private theorem box27034_7_gram365_run0_eq : (box27034_7_gram364_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_7_gram365_run0 := by decide +kernel

private theorem box27034_7_gram365_run : box27034_7_gram364_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_7_gram365_run0 :=
  box27034_7_gram365_run0_eq

private def box27034_7_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram365_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram365_left : Option (Grid 12) := box27034_7_gram365_leftRows.map Grid.ofRows
private theorem box27034_7_gram365_left_eq : splitChild? row27034Orientation.signs box27034_7_gram365_run0 0 0 0 6 (90745389818228) false = box27034_7_gram365_left := by decide +kernel

private def box27034_7_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram365_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram365_right : Option (Grid 12) := box27034_7_gram365_rightRows.map Grid.ofRows
private theorem box27034_7_gram365_right_eq : splitChild? row27034Orientation.signs box27034_7_gram365_run0 0 0 0 6 (90745389818228) true = box27034_7_gram365_right := by decide +kernel

private theorem box27034_7_gram366_run : box27034_7_gram365_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram365_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram365_left

private def box27034_7_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram365_left 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram366_left : Option (Grid 12) := box27034_7_gram366_leftRows.map Grid.ofRows
private theorem box27034_7_gram366_left_eq : splitChild? row27034Orientation.signs box27034_7_gram365_left 0 0 4 6 (-183543774278827) false = box27034_7_gram366_left := by decide +kernel

private def box27034_7_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram365_left 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram366_right : Option (Grid 12) := box27034_7_gram366_rightRows.map Grid.ofRows
private theorem box27034_7_gram366_right_eq : splitChild? row27034Orientation.signs box27034_7_gram365_left 0 0 4 6 (-183543774278827) true = box27034_7_gram366_right := by decide +kernel

private def box27034_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram366_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_7_gram367_run0 : Option (Grid 12) := box27034_7_gram367_run0Rows.map Grid.ofRows
private theorem box27034_7_gram367_run0_eq : (box27034_7_gram366_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_7_gram367_run0 := by decide +kernel

private theorem box27034_7_gram367_run : box27034_7_gram366_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_7_gram367_run0 :=
  box27034_7_gram367_run0_eq

def box27034_7_gram367 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_7_gram367_checked : box27034_7_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram366_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram367_run (by decide +kernel)

private def box27034_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram366_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_7_gram368_run0 : Option (Grid 12) := box27034_7_gram368_run0Rows.map Grid.ofRows
private theorem box27034_7_gram368_run0_eq : (box27034_7_gram366_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_7_gram368_run0 := by decide +kernel

private theorem box27034_7_gram368_run : box27034_7_gram366_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_7_gram368_run0 :=
  box27034_7_gram368_run0_eq

def box27034_7_gram368 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_7_gram368_checked : box27034_7_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram366_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram368_run (by decide +kernel)

def box27034_7_gram366 : Tree 12 := .split 0 0x0 4 6 (-183543774278827) box27034_7_gram367 box27034_7_gram368
private theorem box27034_7_gram366_checked : box27034_7_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram366_run box27034_7_gram366_left_eq box27034_7_gram366_right_eq box27034_7_gram367_checked box27034_7_gram368_checked

private def box27034_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram365_right.bind (run row27034Orientation.signs 4 0xb120321021b0b260))).map Grid.toRows)
private def box27034_7_gram369_run0 : Option (Grid 12) := box27034_7_gram369_run0Rows.map Grid.ofRows
private theorem box27034_7_gram369_run0_eq : (box27034_7_gram365_right.bind (run row27034Orientation.signs 4 0xb120321021b0b260)) = box27034_7_gram369_run0 := by decide +kernel

private theorem box27034_7_gram369_run : box27034_7_gram365_right.bind (run row27034Orientation.signs 4 0xb120321021b0b260) = box27034_7_gram369_run0 :=
  box27034_7_gram369_run0_eq

private def box27034_7_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram369_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram369_left : Option (Grid 12) := box27034_7_gram369_leftRows.map Grid.ofRows
private theorem box27034_7_gram369_left_eq : splitChild? row27034Orientation.signs box27034_7_gram369_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram369_left := by decide +kernel

private def box27034_7_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram369_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram369_right : Option (Grid 12) := box27034_7_gram369_rightRows.map Grid.ofRows
private theorem box27034_7_gram369_right_eq : splitChild? row27034Orientation.signs box27034_7_gram369_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram369_right := by decide +kernel

private def box27034_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram369_left.bind (run row27034Orientation.signs 13 0x429692b3b963426032109364423121b06340b14042b6b4966394))).map Grid.toRows)
private def box27034_7_gram370_run0 : Option (Grid 12) := box27034_7_gram370_run0Rows.map Grid.ofRows
private theorem box27034_7_gram370_run0_eq : (box27034_7_gram369_left.bind (run row27034Orientation.signs 13 0x429692b3b963426032109364423121b06340b14042b6b4966394)) = box27034_7_gram370_run0 := by decide +kernel

private theorem box27034_7_gram370_run : box27034_7_gram369_left.bind (run row27034Orientation.signs 13 0x429692b3b963426032109364423121b06340b14042b6b4966394) = box27034_7_gram370_run0 :=
  box27034_7_gram370_run0_eq

def box27034_7_gram370 : Tree 12 := .close 13 0x429692b3b963426032109364423121b06340b14042b6b4966394
private theorem box27034_7_gram370_checked : box27034_7_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram370_run (by decide +kernel)

private def box27034_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram369_right.bind (run row27034Orientation.signs 8 0x9064904390b6b9649364b064b4636340))).map Grid.toRows)
private def box27034_7_gram371_run0 : Option (Grid 12) := box27034_7_gram371_run0Rows.map Grid.ofRows
private theorem box27034_7_gram371_run0_eq : (box27034_7_gram369_right.bind (run row27034Orientation.signs 8 0x9064904390b6b9649364b064b4636340)) = box27034_7_gram371_run0 := by decide +kernel

private theorem box27034_7_gram371_run : box27034_7_gram369_right.bind (run row27034Orientation.signs 8 0x9064904390b6b9649364b064b4636340) = box27034_7_gram371_run0 :=
  box27034_7_gram371_run0_eq

def box27034_7_gram371 : Tree 12 := .close 8 0x9064904390b6b9649364b064b4636340
private theorem box27034_7_gram371_checked : box27034_7_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram371_run (by decide +kernel)

def box27034_7_gram369 : Tree 12 := .split 4 0xb120321021b0b260 4 6 (-183543774278827) box27034_7_gram370 box27034_7_gram371
private theorem box27034_7_gram369_checked : box27034_7_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram369_run box27034_7_gram369_left_eq box27034_7_gram369_right_eq box27034_7_gram370_checked box27034_7_gram371_checked

def box27034_7_gram365 : Tree 12 := .split 2 0xb140b310 0 6 (90745389818228) box27034_7_gram366 box27034_7_gram369
private theorem box27034_7_gram365_checked : box27034_7_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram365_run box27034_7_gram365_left_eq box27034_7_gram365_right_eq box27034_7_gram366_checked box27034_7_gram369_checked

private def box27034_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram364_right.bind (run row27034Orientation.signs 2 0x50b3b140))).map Grid.toRows)
private def box27034_7_gram372_run0 : Option (Grid 12) := box27034_7_gram372_run0Rows.map Grid.ofRows
private theorem box27034_7_gram372_run0_eq : (box27034_7_gram364_right.bind (run row27034Orientation.signs 2 0x50b3b140)) = box27034_7_gram372_run0 := by decide +kernel

private theorem box27034_7_gram372_run : box27034_7_gram364_right.bind (run row27034Orientation.signs 2 0x50b3b140) = box27034_7_gram372_run0 :=
  box27034_7_gram372_run0_eq

private def box27034_7_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram372_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram372_left : Option (Grid 12) := box27034_7_gram372_leftRows.map Grid.ofRows
private theorem box27034_7_gram372_left_eq : splitChild? row27034Orientation.signs box27034_7_gram372_run0 0 0 0 6 (90745389818228) false = box27034_7_gram372_left := by decide +kernel

private def box27034_7_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram372_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram372_right : Option (Grid 12) := box27034_7_gram372_rightRows.map Grid.ofRows
private theorem box27034_7_gram372_right_eq : splitChild? row27034Orientation.signs box27034_7_gram372_run0 0 0 0 6 (90745389818228) true = box27034_7_gram372_right := by decide +kernel

private def box27034_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram372_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_7_gram373_run0 : Option (Grid 12) := box27034_7_gram373_run0Rows.map Grid.ofRows
private theorem box27034_7_gram373_run0_eq : (box27034_7_gram372_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_7_gram373_run0 := by decide +kernel

private theorem box27034_7_gram373_run : box27034_7_gram372_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_7_gram373_run0 :=
  box27034_7_gram373_run0_eq

private def box27034_7_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram373_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram373_left : Option (Grid 12) := box27034_7_gram373_leftRows.map Grid.ofRows
private theorem box27034_7_gram373_left_eq : splitChild? row27034Orientation.signs box27034_7_gram373_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram373_left := by decide +kernel

private def box27034_7_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram373_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram373_right : Option (Grid 12) := box27034_7_gram373_rightRows.map Grid.ofRows
private theorem box27034_7_gram373_right_eq : splitChild? row27034Orientation.signs box27034_7_gram373_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram373_right := by decide +kernel

private def box27034_7_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram373_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_7_gram374_run0 : Option (Grid 12) := box27034_7_gram374_run0Rows.map Grid.ofRows
private theorem box27034_7_gram374_run0_eq : (box27034_7_gram373_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_7_gram374_run0 := by decide +kernel

private theorem box27034_7_gram374_run : box27034_7_gram373_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_7_gram374_run0 :=
  box27034_7_gram374_run0_eq

def box27034_7_gram374 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_7_gram374_checked : box27034_7_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram374_run (by decide +kernel)

private def box27034_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram373_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_7_gram375_run0 : Option (Grid 12) := box27034_7_gram375_run0Rows.map Grid.ofRows
private theorem box27034_7_gram375_run0_eq : (box27034_7_gram373_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_7_gram375_run0 := by decide +kernel

private theorem box27034_7_gram375_run : box27034_7_gram373_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_7_gram375_run0 :=
  box27034_7_gram375_run0_eq

def box27034_7_gram375 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_7_gram375_checked : box27034_7_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram375_run (by decide +kernel)

def box27034_7_gram373 : Tree 12 := .split 1 0xb310 4 6 (-183543774278827) box27034_7_gram374 box27034_7_gram375
private theorem box27034_7_gram373_checked : box27034_7_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram372_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram373_run box27034_7_gram373_left_eq box27034_7_gram373_right_eq box27034_7_gram374_checked box27034_7_gram375_checked

private def box27034_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram372_right.bind (run row27034Orientation.signs 26 0x423121b03210b16561b021b04260b16561b0b16561b0b16561b0b16561b0b16561b0b16565b3b31061b0b120936465b0b2606340))).map Grid.toRows)
private def box27034_7_gram376_run0 : Option (Grid 12) := box27034_7_gram376_run0Rows.map Grid.ofRows
private theorem box27034_7_gram376_run0_eq : (box27034_7_gram372_right.bind (run row27034Orientation.signs 26 0x423121b03210b16561b021b04260b16561b0b16561b0b16561b0b16561b0b16561b0b16565b3b31061b0b120936465b0b2606340)) = box27034_7_gram376_run0 := by decide +kernel

private theorem box27034_7_gram376_run : box27034_7_gram372_right.bind (run row27034Orientation.signs 26 0x423121b03210b16561b021b04260b16561b0b16561b0b16561b0b16561b0b16561b0b16565b3b31061b0b120936465b0b2606340) = box27034_7_gram376_run0 :=
  box27034_7_gram376_run0_eq

private def box27034_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram376_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram376_left : Option (Grid 12) := box27034_7_gram376_leftRows.map Grid.ofRows
private theorem box27034_7_gram376_left_eq : splitChild? row27034Orientation.signs box27034_7_gram376_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram376_left := by decide +kernel

private def box27034_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram376_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram376_right : Option (Grid 12) := box27034_7_gram376_rightRows.map Grid.ofRows
private theorem box27034_7_gram376_right_eq : splitChild? row27034Orientation.signs box27034_7_gram376_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram376_right := by decide +kernel

private def box27034_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram376_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b463634042b6b4966394936442606340))).map Grid.toRows)
private def box27034_7_gram377_run0 : Option (Grid 12) := box27034_7_gram377_run0Rows.map Grid.ofRows
private theorem box27034_7_gram377_run0_eq : (box27034_7_gram376_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b463634042b6b4966394936442606340)) = box27034_7_gram377_run0 := by decide +kernel

private theorem box27034_7_gram377_run : box27034_7_gram376_left.bind (run row27034Orientation.signs 12 0x429692b492b3b963b463634042b6b4966394936442606340) = box27034_7_gram377_run0 :=
  box27034_7_gram377_run0_eq

def box27034_7_gram377 : Tree 12 := .close 12 0x429692b492b3b963b463634042b6b4966394936442606340
private theorem box27034_7_gram377_checked : box27034_7_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram377_run (by decide +kernel)

private def box27034_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram376_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_7_gram378_run0 : Option (Grid 12) := box27034_7_gram378_run0Rows.map Grid.ofRows
private theorem box27034_7_gram378_run0_eq : (box27034_7_gram376_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_7_gram378_run0 := by decide +kernel

private theorem box27034_7_gram378_run : box27034_7_gram376_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_7_gram378_run0 :=
  box27034_7_gram378_run0_eq

def box27034_7_gram378 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_7_gram378_checked : box27034_7_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram378_run (by decide +kernel)

def box27034_7_gram376 : Tree 12 := .split 26 0x423121b03210b16561b021b04260b16561b0b16561b0b16561b0b16561b0b16561b0b16565b3b31061b0b120936465b0b2606340 4 6 (-183543774278827) box27034_7_gram377 box27034_7_gram378
private theorem box27034_7_gram376_checked : box27034_7_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram376_run box27034_7_gram376_left_eq box27034_7_gram376_right_eq box27034_7_gram377_checked box27034_7_gram378_checked

def box27034_7_gram372 : Tree 12 := .split 2 0x50b3b140 0 6 (90745389818228) box27034_7_gram373 box27034_7_gram376
private theorem box27034_7_gram372_checked : box27034_7_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram364_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram372_run box27034_7_gram372_left_eq box27034_7_gram372_right_eq box27034_7_gram373_checked box27034_7_gram376_checked

def box27034_7_gram364 : Tree 12 := .split 2 0xb4966394 0 11 (135943077060231) box27034_7_gram365 box27034_7_gram372
private theorem box27034_7_gram364_checked : box27034_7_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram363_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram364_run box27034_7_gram364_left_eq box27034_7_gram364_right_eq box27034_7_gram365_checked box27034_7_gram372_checked

private theorem box27034_7_gram379_run : box27034_7_gram363_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram363_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram363_right

private def box27034_7_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram363_right 0 0 0 11 (135943077060231) false).map Grid.toRows)
private def box27034_7_gram379_left : Option (Grid 12) := box27034_7_gram379_leftRows.map Grid.ofRows
private theorem box27034_7_gram379_left_eq : splitChild? row27034Orientation.signs box27034_7_gram363_right 0 0 0 11 (135943077060231) false = box27034_7_gram379_left := by decide +kernel

private def box27034_7_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram363_right 0 0 0 11 (135943077060231) true).map Grid.toRows)
private def box27034_7_gram379_right : Option (Grid 12) := box27034_7_gram379_rightRows.map Grid.ofRows
private theorem box27034_7_gram379_right_eq : splitChild? row27034Orientation.signs box27034_7_gram363_right 0 0 0 11 (135943077060231) true = box27034_7_gram379_right := by decide +kernel

private def box27034_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram379_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_7_gram380_run0 : Option (Grid 12) := box27034_7_gram380_run0Rows.map Grid.ofRows
private theorem box27034_7_gram380_run0_eq : (box27034_7_gram379_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_7_gram380_run0 := by decide +kernel

private theorem box27034_7_gram380_run : box27034_7_gram379_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_7_gram380_run0 :=
  box27034_7_gram380_run0_eq

private def box27034_7_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram380_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram380_left : Option (Grid 12) := box27034_7_gram380_leftRows.map Grid.ofRows
private theorem box27034_7_gram380_left_eq : splitChild? row27034Orientation.signs box27034_7_gram380_run0 0 0 0 6 (90745389818228) false = box27034_7_gram380_left := by decide +kernel

private def box27034_7_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram380_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram380_right : Option (Grid 12) := box27034_7_gram380_rightRows.map Grid.ofRows
private theorem box27034_7_gram380_right_eq : splitChild? row27034Orientation.signs box27034_7_gram380_run0 0 0 0 6 (90745389818228) true = box27034_7_gram380_right := by decide +kernel

private def box27034_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram380_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260))).map Grid.toRows)
private def box27034_7_gram381_run0 : Option (Grid 12) := box27034_7_gram381_run0Rows.map Grid.ofRows
private theorem box27034_7_gram381_run0_eq : (box27034_7_gram380_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260)) = box27034_7_gram381_run0 := by decide +kernel

private theorem box27034_7_gram381_run : box27034_7_gram380_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260) = box27034_7_gram381_run0 :=
  box27034_7_gram381_run0_eq

def box27034_7_gram381 : Tree 12 := .close 9 0xb054b462b4606420426042b6423121b0b260
private theorem box27034_7_gram381_checked : box27034_7_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram381_run (by decide +kernel)

private def box27034_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram380_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_7_gram382_run0 : Option (Grid 12) := box27034_7_gram382_run0Rows.map Grid.ofRows
private theorem box27034_7_gram382_run0_eq : (box27034_7_gram380_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_7_gram382_run0 := by decide +kernel

private theorem box27034_7_gram382_run : box27034_7_gram380_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_7_gram382_run0 :=
  box27034_7_gram382_run0_eq

private def box27034_7_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram382_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram382_left : Option (Grid 12) := box27034_7_gram382_leftRows.map Grid.ofRows
private theorem box27034_7_gram382_left_eq : splitChild? row27034Orientation.signs box27034_7_gram382_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram382_left := by decide +kernel

private def box27034_7_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram382_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram382_right : Option (Grid 12) := box27034_7_gram382_rightRows.map Grid.ofRows
private theorem box27034_7_gram382_right_eq : splitChild? row27034Orientation.signs box27034_7_gram382_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram382_right := by decide +kernel

private def box27034_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram382_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_7_gram383_run0 : Option (Grid 12) := box27034_7_gram383_run0Rows.map Grid.ofRows
private theorem box27034_7_gram383_run0_eq : (box27034_7_gram382_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_7_gram383_run0 := by decide +kernel

private theorem box27034_7_gram383_run : box27034_7_gram382_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_7_gram383_run0 :=
  box27034_7_gram383_run0_eq

def box27034_7_gram383 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_7_gram383_checked : box27034_7_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram382_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram383_run (by decide +kernel)

private def box27034_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram382_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_7_gram384_run0 : Option (Grid 12) := box27034_7_gram384_run0Rows.map Grid.ofRows
private theorem box27034_7_gram384_run0_eq : (box27034_7_gram382_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_7_gram384_run0 := by decide +kernel

private theorem box27034_7_gram384_run : box27034_7_gram382_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_7_gram384_run0 :=
  box27034_7_gram384_run0_eq

def box27034_7_gram384 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_7_gram384_checked : box27034_7_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram382_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram384_run (by decide +kernel)

def box27034_7_gram382 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-137144582048528) box27034_7_gram383 box27034_7_gram384
private theorem box27034_7_gram382_checked : box27034_7_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram380_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram382_run box27034_7_gram382_left_eq box27034_7_gram382_right_eq box27034_7_gram383_checked box27034_7_gram384_checked

def box27034_7_gram380 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (90745389818228) box27034_7_gram381 box27034_7_gram382
private theorem box27034_7_gram380_checked : box27034_7_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram380_run box27034_7_gram380_left_eq box27034_7_gram380_right_eq box27034_7_gram381_checked box27034_7_gram382_checked

private def box27034_7_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram379_right.bind (run row27034Orientation.signs 12 0x42606042423121b0b1404210321042b621b0b460b260b430))).map Grid.toRows)
private def box27034_7_gram385_run0 : Option (Grid 12) := box27034_7_gram385_run0Rows.map Grid.ofRows
private theorem box27034_7_gram385_run0_eq : (box27034_7_gram379_right.bind (run row27034Orientation.signs 12 0x42606042423121b0b1404210321042b621b0b460b260b430)) = box27034_7_gram385_run0 := by decide +kernel

private theorem box27034_7_gram385_run : box27034_7_gram379_right.bind (run row27034Orientation.signs 12 0x42606042423121b0b1404210321042b621b0b460b260b430) = box27034_7_gram385_run0 :=
  box27034_7_gram385_run0_eq

def box27034_7_gram385 : Tree 12 := .close 12 0x42606042423121b0b1404210321042b621b0b460b260b430
private theorem box27034_7_gram385_checked : box27034_7_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram385_run (by decide +kernel)

def box27034_7_gram379 : Tree 12 := .split 0 0x0 0 11 (135943077060231) box27034_7_gram380 box27034_7_gram385
private theorem box27034_7_gram379_checked : box27034_7_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram363_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram379_run box27034_7_gram379_left_eq box27034_7_gram379_right_eq box27034_7_gram380_checked box27034_7_gram385_checked

def box27034_7_gram363 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram364 box27034_7_gram379
private theorem box27034_7_gram363_checked : box27034_7_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram341_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram363_run box27034_7_gram363_left_eq box27034_7_gram363_right_eq box27034_7_gram364_checked box27034_7_gram379_checked

def box27034_7_gram341 : Tree 12 := .split 0 0x0 0 6 (67545793703079) box27034_7_gram342 box27034_7_gram363
private theorem box27034_7_gram341_checked : box27034_7_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram340_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram341_run box27034_7_gram341_left_eq box27034_7_gram341_right_eq box27034_7_gram342_checked box27034_7_gram363_checked

private def box27034_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram340_right.bind (run row27034Orientation.signs 8 0x80b38410b31080b350b3b430b120b310))).map Grid.toRows)
private def box27034_7_gram386_run0 : Option (Grid 12) := box27034_7_gram386_run0Rows.map Grid.ofRows
private theorem box27034_7_gram386_run0_eq : (box27034_7_gram340_right.bind (run row27034Orientation.signs 8 0x80b38410b31080b350b3b430b120b310)) = box27034_7_gram386_run0 := by decide +kernel

private theorem box27034_7_gram386_run : box27034_7_gram340_right.bind (run row27034Orientation.signs 8 0x80b38410b31080b350b3b430b120b310) = box27034_7_gram386_run0 :=
  box27034_7_gram386_run0_eq

private def box27034_7_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram386_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram386_left : Option (Grid 12) := box27034_7_gram386_leftRows.map Grid.ofRows
private theorem box27034_7_gram386_left_eq : splitChild? row27034Orientation.signs box27034_7_gram386_run0 0 0 0 6 (67545793703079) false = box27034_7_gram386_left := by decide +kernel

private def box27034_7_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram386_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram386_right : Option (Grid 12) := box27034_7_gram386_rightRows.map Grid.ofRows
private theorem box27034_7_gram386_right_eq : splitChild? row27034Orientation.signs box27034_7_gram386_run0 0 0 0 6 (67545793703079) true = box27034_7_gram386_right := by decide +kernel

private def box27034_7_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram386_left.bind (run row27034Orientation.signs 2 0x63b06140))).map Grid.toRows)
private def box27034_7_gram387_run0 : Option (Grid 12) := box27034_7_gram387_run0Rows.map Grid.ofRows
private theorem box27034_7_gram387_run0_eq : (box27034_7_gram386_left.bind (run row27034Orientation.signs 2 0x63b06140)) = box27034_7_gram387_run0 := by decide +kernel

private theorem box27034_7_gram387_run : box27034_7_gram386_left.bind (run row27034Orientation.signs 2 0x63b06140) = box27034_7_gram387_run0 :=
  box27034_7_gram387_run0_eq

private def box27034_7_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram387_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram387_left : Option (Grid 12) := box27034_7_gram387_leftRows.map Grid.ofRows
private theorem box27034_7_gram387_left_eq : splitChild? row27034Orientation.signs box27034_7_gram387_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram387_left := by decide +kernel

private def box27034_7_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram387_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram387_right : Option (Grid 12) := box27034_7_gram387_rightRows.map Grid.ofRows
private theorem box27034_7_gram387_right_eq : splitChild? row27034Orientation.signs box27034_7_gram387_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram387_right := by decide +kernel

private def box27034_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram387_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_7_gram388_run0 : Option (Grid 12) := box27034_7_gram388_run0Rows.map Grid.ofRows
private theorem box27034_7_gram388_run0_eq : (box27034_7_gram387_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_7_gram388_run0 := by decide +kernel

private theorem box27034_7_gram388_run : box27034_7_gram387_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_7_gram388_run0 :=
  box27034_7_gram388_run0_eq

private def box27034_7_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram388_run0 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram388_left : Option (Grid 12) := box27034_7_gram388_leftRows.map Grid.ofRows
private theorem box27034_7_gram388_left_eq : splitChild? row27034Orientation.signs box27034_7_gram388_run0 0 0 0 11 (183143272616061) false = box27034_7_gram388_left := by decide +kernel

private def box27034_7_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram388_run0 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram388_right : Option (Grid 12) := box27034_7_gram388_rightRows.map Grid.ofRows
private theorem box27034_7_gram388_right_eq : splitChild? row27034Orientation.signs box27034_7_gram388_run0 0 0 0 11 (183143272616061) true = box27034_7_gram388_right := by decide +kernel

private def box27034_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram388_left.bind (run row27034Orientation.signs 5 0x936463b486b0b430b310))).map Grid.toRows)
private def box27034_7_gram389_run0 : Option (Grid 12) := box27034_7_gram389_run0Rows.map Grid.ofRows
private theorem box27034_7_gram389_run0_eq : (box27034_7_gram388_left.bind (run row27034Orientation.signs 5 0x936463b486b0b430b310)) = box27034_7_gram389_run0 := by decide +kernel

private theorem box27034_7_gram389_run : box27034_7_gram388_left.bind (run row27034Orientation.signs 5 0x936463b486b0b430b310) = box27034_7_gram389_run0 :=
  box27034_7_gram389_run0_eq

private def box27034_7_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram389_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram389_left : Option (Grid 12) := box27034_7_gram389_leftRows.map Grid.ofRows
private theorem box27034_7_gram389_left_eq : splitChild? row27034Orientation.signs box27034_7_gram389_run0 0 0 0 6 (44346197587929) false = box27034_7_gram389_left := by decide +kernel

private def box27034_7_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram389_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram389_right : Option (Grid 12) := box27034_7_gram389_rightRows.map Grid.ofRows
private theorem box27034_7_gram389_right_eq : splitChild? row27034Orientation.signs box27034_7_gram389_run0 0 0 0 6 (44346197587929) true = box27034_7_gram389_right := by decide +kernel

private def box27034_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram389_left.bind (run row27034Orientation.signs 6 0x806480438460843080b686b0))).map Grid.toRows)
private def box27034_7_gram390_run0 : Option (Grid 12) := box27034_7_gram390_run0Rows.map Grid.ofRows
private theorem box27034_7_gram390_run0_eq : (box27034_7_gram389_left.bind (run row27034Orientation.signs 6 0x806480438460843080b686b0)) = box27034_7_gram390_run0 := by decide +kernel

private theorem box27034_7_gram390_run : box27034_7_gram389_left.bind (run row27034Orientation.signs 6 0x806480438460843080b686b0) = box27034_7_gram390_run0 :=
  box27034_7_gram390_run0_eq

def box27034_7_gram390 : Tree 12 := .close 6 0x806480438460843080b686b0
private theorem box27034_7_gram390_checked : box27034_7_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram389_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram390_run (by decide +kernel)

private def box27034_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram389_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b460b2606340))).map Grid.toRows)
private def box27034_7_gram391_run0 : Option (Grid 12) := box27034_7_gram391_run0Rows.map Grid.ofRows
private theorem box27034_7_gram391_run0_eq : (box27034_7_gram389_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b460b2606340)) = box27034_7_gram391_run0 := by decide +kernel

private theorem box27034_7_gram391_run : box27034_7_gram389_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b460b2606340) = box27034_7_gram391_run0 :=
  box27034_7_gram391_run0_eq

def box27034_7_gram391 : Tree 12 := .close 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b460b2606340
private theorem box27034_7_gram391_checked : box27034_7_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram389_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram391_run (by decide +kernel)

def box27034_7_gram389 : Tree 12 := .split 5 0x936463b486b0b430b310 0 6 (44346197587929) box27034_7_gram390 box27034_7_gram391
private theorem box27034_7_gram389_checked : box27034_7_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram389_run box27034_7_gram389_left_eq box27034_7_gram389_right_eq box27034_7_gram390_checked box27034_7_gram391_checked

private def box27034_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram388_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram392_run0 : Option (Grid 12) := box27034_7_gram392_run0Rows.map Grid.ofRows
private theorem box27034_7_gram392_run0_eq : (box27034_7_gram388_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram392_run0 := by decide +kernel

private theorem box27034_7_gram392_run : box27034_7_gram388_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram392_run0 :=
  box27034_7_gram392_run0_eq

def box27034_7_gram392 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram392_checked : box27034_7_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram388_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram392_run (by decide +kernel)

def box27034_7_gram388 : Tree 12 := .split 1 0x6394 0 11 (183143272616061) box27034_7_gram389 box27034_7_gram392
private theorem box27034_7_gram388_checked : box27034_7_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram388_run box27034_7_gram388_left_eq box27034_7_gram388_right_eq box27034_7_gram389_checked box27034_7_gram392_checked

private def box27034_7_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram387_right.bind (run row27034Orientation.signs 9 0x6483864384606340631084b6614386406340))).map Grid.toRows)
private def box27034_7_gram393_run0 : Option (Grid 12) := box27034_7_gram393_run0Rows.map Grid.ofRows
private theorem box27034_7_gram393_run0_eq : (box27034_7_gram387_right.bind (run row27034Orientation.signs 9 0x6483864384606340631084b6614386406340)) = box27034_7_gram393_run0 := by decide +kernel

private theorem box27034_7_gram393_run : box27034_7_gram387_right.bind (run row27034Orientation.signs 9 0x6483864384606340631084b6614386406340) = box27034_7_gram393_run0 :=
  box27034_7_gram393_run0_eq

def box27034_7_gram393 : Tree 12 := .close 9 0x6483864384606340631084b6614386406340
private theorem box27034_7_gram393_checked : box27034_7_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram393_run (by decide +kernel)

def box27034_7_gram387 : Tree 12 := .split 2 0x63b06140 4 6 (-160344178163677) box27034_7_gram388 box27034_7_gram393
private theorem box27034_7_gram387_checked : box27034_7_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram387_run box27034_7_gram387_left_eq box27034_7_gram387_right_eq box27034_7_gram388_checked box27034_7_gram393_checked

private theorem box27034_7_gram394_run : box27034_7_gram386_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram386_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram386_right

private def box27034_7_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram386_right 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram394_left : Option (Grid 12) := box27034_7_gram394_leftRows.map Grid.ofRows
private theorem box27034_7_gram394_left_eq : splitChild? row27034Orientation.signs box27034_7_gram386_right 0 0 4 6 (-160344178163677) false = box27034_7_gram394_left := by decide +kernel

private def box27034_7_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram386_right 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram394_right : Option (Grid 12) := box27034_7_gram394_rightRows.map Grid.ofRows
private theorem box27034_7_gram394_right_eq : splitChild? row27034Orientation.signs box27034_7_gram386_right 0 0 4 6 (-160344178163677) true = box27034_7_gram394_right := by decide +kernel

private def box27034_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram394_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_7_gram395_run0 : Option (Grid 12) := box27034_7_gram395_run0Rows.map Grid.ofRows
private theorem box27034_7_gram395_run0_eq : (box27034_7_gram394_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_7_gram395_run0 := by decide +kernel

private theorem box27034_7_gram395_run : box27034_7_gram394_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_7_gram395_run0 :=
  box27034_7_gram395_run0_eq

private def box27034_7_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram395_run0 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram395_left : Option (Grid 12) := box27034_7_gram395_leftRows.map Grid.ofRows
private theorem box27034_7_gram395_left_eq : splitChild? row27034Orientation.signs box27034_7_gram395_run0 0 0 0 11 (183143272616061) false = box27034_7_gram395_left := by decide +kernel

private def box27034_7_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram395_run0 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram395_right : Option (Grid 12) := box27034_7_gram395_rightRows.map Grid.ofRows
private theorem box27034_7_gram395_right_eq : splitChild? row27034Orientation.signs box27034_7_gram395_run0 0 0 0 11 (183143272616061) true = box27034_7_gram395_right := by decide +kernel

private def box27034_7_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram395_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_7_gram396_run0 : Option (Grid 12) := box27034_7_gram396_run0Rows.map Grid.ofRows
private theorem box27034_7_gram396_run0_eq : (box27034_7_gram395_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_7_gram396_run0 := by decide +kernel

private theorem box27034_7_gram396_run : box27034_7_gram395_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_7_gram396_run0 :=
  box27034_7_gram396_run0_eq

private def box27034_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram396_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram396_left : Option (Grid 12) := box27034_7_gram396_leftRows.map Grid.ofRows
private theorem box27034_7_gram396_left_eq : splitChild? row27034Orientation.signs box27034_7_gram396_run0 0 0 0 6 (90745389818228) false = box27034_7_gram396_left := by decide +kernel

private def box27034_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram396_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram396_right : Option (Grid 12) := box27034_7_gram396_rightRows.map Grid.ofRows
private theorem box27034_7_gram396_right_eq : splitChild? row27034Orientation.signs box27034_7_gram396_run0 0 0 0 6 (90745389818228) true = box27034_7_gram396_right := by decide +kernel

private def box27034_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram396_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460))).map Grid.toRows)
private def box27034_7_gram397_run0 : Option (Grid 12) := box27034_7_gram397_run0Rows.map Grid.ofRows
private theorem box27034_7_gram397_run0_eq : (box27034_7_gram396_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460)) = box27034_7_gram397_run0 := by decide +kernel

private theorem box27034_7_gram397_run : box27034_7_gram396_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460) = box27034_7_gram397_run0 :=
  box27034_7_gram397_run0_eq

def box27034_7_gram397 : Tree 12 := .close 6 0xb396639493b663b4b943b460
private theorem box27034_7_gram397_checked : box27034_7_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram396_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram397_run (by decide +kernel)

private def box27034_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram396_right.bind (run row27034Orientation.signs 31 0x6420429692b4b96492b3b963b462604242606340642032104260214042312140321042312140b4104231b120b310321042b6936421b0b260b16063406120))).map Grid.toRows)
private def box27034_7_gram398_run0 : Option (Grid 12) := box27034_7_gram398_run0Rows.map Grid.ofRows
private theorem box27034_7_gram398_run0_eq : (box27034_7_gram396_right.bind (run row27034Orientation.signs 31 0x6420429692b4b96492b3b963b462604242606340642032104260214042312140321042312140b4104231b120b310321042b6936421b0b260b16063406120)) = box27034_7_gram398_run0 := by decide +kernel

private theorem box27034_7_gram398_run : box27034_7_gram396_right.bind (run row27034Orientation.signs 31 0x6420429692b4b96492b3b963b462604242606340642032104260214042312140321042312140b4104231b120b310321042b6936421b0b260b16063406120) = box27034_7_gram398_run0 :=
  box27034_7_gram398_run0_eq

def box27034_7_gram398 : Tree 12 := .close 31 0x6420429692b4b96492b3b963b462604242606340642032104260214042312140321042312140b4104231b120b310321042b6936421b0b260b16063406120
private theorem box27034_7_gram398_checked : box27034_7_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram398_run (by decide +kernel)

def box27034_7_gram396 : Tree 12 := .split 3 0xb430b130b310 0 6 (90745389818228) box27034_7_gram397 box27034_7_gram398
private theorem box27034_7_gram396_checked : box27034_7_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram395_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram396_run box27034_7_gram396_left_eq box27034_7_gram396_right_eq box27034_7_gram397_checked box27034_7_gram398_checked

private def box27034_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram395_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram399_run0 : Option (Grid 12) := box27034_7_gram399_run0Rows.map Grid.ofRows
private theorem box27034_7_gram399_run0_eq : (box27034_7_gram395_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram399_run0 := by decide +kernel

private theorem box27034_7_gram399_run : box27034_7_gram395_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram399_run0 :=
  box27034_7_gram399_run0_eq

def box27034_7_gram399 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram399_checked : box27034_7_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram395_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram399_run (by decide +kernel)

def box27034_7_gram395 : Tree 12 := .split 3 0x936463946340 0 11 (183143272616061) box27034_7_gram396 box27034_7_gram399
private theorem box27034_7_gram395_checked : box27034_7_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram394_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram395_run box27034_7_gram395_left_eq box27034_7_gram395_right_eq box27034_7_gram396_checked box27034_7_gram399_checked

private theorem box27034_7_gram400_run : box27034_7_gram394_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram394_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram394_right

private def box27034_7_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram394_right 0 0 0 11 (183143272616061) false).map Grid.toRows)
private def box27034_7_gram400_left : Option (Grid 12) := box27034_7_gram400_leftRows.map Grid.ofRows
private theorem box27034_7_gram400_left_eq : splitChild? row27034Orientation.signs box27034_7_gram394_right 0 0 0 11 (183143272616061) false = box27034_7_gram400_left := by decide +kernel

private def box27034_7_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram394_right 0 0 0 11 (183143272616061) true).map Grid.toRows)
private def box27034_7_gram400_right : Option (Grid 12) := box27034_7_gram400_rightRows.map Grid.ofRows
private theorem box27034_7_gram400_right_eq : splitChild? row27034Orientation.signs box27034_7_gram394_right 0 0 0 11 (183143272616061) true = box27034_7_gram400_right := by decide +kernel

private def box27034_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram400_left.bind (run row27034Orientation.signs 12 0x6540541050b660b565b36540541063b454b365b0b460b310))).map Grid.toRows)
private def box27034_7_gram401_run0 : Option (Grid 12) := box27034_7_gram401_run0Rows.map Grid.ofRows
private theorem box27034_7_gram401_run0_eq : (box27034_7_gram400_left.bind (run row27034Orientation.signs 12 0x6540541050b660b565b36540541063b454b365b0b460b310)) = box27034_7_gram401_run0 := by decide +kernel

private theorem box27034_7_gram401_run : box27034_7_gram400_left.bind (run row27034Orientation.signs 12 0x6540541050b660b565b36540541063b454b365b0b460b310) = box27034_7_gram401_run0 :=
  box27034_7_gram401_run0_eq

def box27034_7_gram401 : Tree 12 := .close 12 0x6540541050b660b565b36540541063b454b365b0b460b310
private theorem box27034_7_gram401_checked : box27034_7_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram400_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram401_run (by decide +kernel)

private def box27034_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram400_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_7_gram402_run0 : Option (Grid 12) := box27034_7_gram402_run0Rows.map Grid.ofRows
private theorem box27034_7_gram402_run0_eq : (box27034_7_gram400_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_7_gram402_run0 := by decide +kernel

private theorem box27034_7_gram402_run : box27034_7_gram400_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_7_gram402_run0 :=
  box27034_7_gram402_run0_eq

def box27034_7_gram402 : Tree 12 := .close 1 0xb130
private theorem box27034_7_gram402_checked : box27034_7_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram400_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram402_run (by decide +kernel)

def box27034_7_gram400 : Tree 12 := .split 0 0x0 0 11 (183143272616061) box27034_7_gram401 box27034_7_gram402
private theorem box27034_7_gram400_checked : box27034_7_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram394_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram400_run box27034_7_gram400_left_eq box27034_7_gram400_right_eq box27034_7_gram401_checked box27034_7_gram402_checked

def box27034_7_gram394 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram395 box27034_7_gram400
private theorem box27034_7_gram394_checked : box27034_7_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram394_run box27034_7_gram394_left_eq box27034_7_gram394_right_eq box27034_7_gram395_checked box27034_7_gram400_checked

def box27034_7_gram386 : Tree 12 := .split 8 0x80b38410b31080b350b3b430b120b310 0 6 (67545793703079) box27034_7_gram387 box27034_7_gram394
private theorem box27034_7_gram386_checked : box27034_7_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram340_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram386_run box27034_7_gram386_left_eq box27034_7_gram386_right_eq box27034_7_gram387_checked box27034_7_gram394_checked

def box27034_7_gram340 : Tree 12 := .split 1 0x6394 0 11 (159543174838146) box27034_7_gram341 box27034_7_gram386
private theorem box27034_7_gram340_checked : box27034_7_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram339_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram340_run box27034_7_gram340_left_eq box27034_7_gram340_right_eq box27034_7_gram341_checked box27034_7_gram386_checked

private theorem box27034_7_gram403_run : box27034_7_gram339_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram339_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram339_right

private def box27034_7_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram339_right 0 0 0 11 (159543174838146) false).map Grid.toRows)
private def box27034_7_gram403_left : Option (Grid 12) := box27034_7_gram403_leftRows.map Grid.ofRows
private theorem box27034_7_gram403_left_eq : splitChild? row27034Orientation.signs box27034_7_gram339_right 0 0 0 11 (159543174838146) false = box27034_7_gram403_left := by decide +kernel

private def box27034_7_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram339_right 0 0 0 11 (159543174838146) true).map Grid.toRows)
private def box27034_7_gram403_right : Option (Grid 12) := box27034_7_gram403_rightRows.map Grid.ofRows
private theorem box27034_7_gram403_right_eq : splitChild? row27034Orientation.signs box27034_7_gram339_right 0 0 0 11 (159543174838146) true = box27034_7_gram403_right := by decide +kernel

private def box27034_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram403_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_7_gram404_run0 : Option (Grid 12) := box27034_7_gram404_run0Rows.map Grid.ofRows
private theorem box27034_7_gram404_run0_eq : (box27034_7_gram403_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_7_gram404_run0 := by decide +kernel

private theorem box27034_7_gram404_run : box27034_7_gram403_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_7_gram404_run0 :=
  box27034_7_gram404_run0_eq

private def box27034_7_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram404_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram404_left : Option (Grid 12) := box27034_7_gram404_leftRows.map Grid.ofRows
private theorem box27034_7_gram404_left_eq : splitChild? row27034Orientation.signs box27034_7_gram404_run0 0 0 0 6 (67545793703079) false = box27034_7_gram404_left := by decide +kernel

private def box27034_7_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram404_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram404_right : Option (Grid 12) := box27034_7_gram404_rightRows.map Grid.ofRows
private theorem box27034_7_gram404_right_eq : splitChild? row27034Orientation.signs box27034_7_gram404_run0 0 0 0 6 (67545793703079) true = box27034_7_gram404_right := by decide +kernel

private def box27034_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram404_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320))).map Grid.toRows)
private def box27034_7_gram405_run0 : Option (Grid 12) := box27034_7_gram405_run0Rows.map Grid.ofRows
private theorem box27034_7_gram405_run0_eq : (box27034_7_gram404_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320)) = box27034_7_gram405_run0 := by decide +kernel

private theorem box27034_7_gram405_run : box27034_7_gram404_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320) = box27034_7_gram405_run0 :=
  box27034_7_gram405_run0_eq

def box27034_7_gram405 : Tree 12 := .close 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320
private theorem box27034_7_gram405_checked : box27034_7_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram404_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram405_run (by decide +kernel)

private def box27034_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram404_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260))).map Grid.toRows)
private def box27034_7_gram406_run0 : Option (Grid 12) := box27034_7_gram406_run0Rows.map Grid.ofRows
private theorem box27034_7_gram406_run0_eq : (box27034_7_gram404_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260)) = box27034_7_gram406_run0 := by decide +kernel

private theorem box27034_7_gram406_run : box27034_7_gram404_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260) = box27034_7_gram406_run0 :=
  box27034_7_gram406_run0_eq

private def box27034_7_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram406_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram406_left : Option (Grid 12) := box27034_7_gram406_leftRows.map Grid.ofRows
private theorem box27034_7_gram406_left_eq : splitChild? row27034Orientation.signs box27034_7_gram406_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram406_left := by decide +kernel

private def box27034_7_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram406_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram406_right : Option (Grid 12) := box27034_7_gram406_rightRows.map Grid.ofRows
private theorem box27034_7_gram406_right_eq : splitChild? row27034Orientation.signs box27034_7_gram406_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram406_right := by decide +kernel

private def box27034_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram406_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340))).map Grid.toRows)
private def box27034_7_gram407_run0 : Option (Grid 12) := box27034_7_gram407_run0Rows.map Grid.ofRows
private theorem box27034_7_gram407_run0_eq : (box27034_7_gram406_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340)) = box27034_7_gram407_run0 := by decide +kernel

private theorem box27034_7_gram407_run : box27034_7_gram406_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340) = box27034_7_gram407_run0 :=
  box27034_7_gram407_run0_eq

def box27034_7_gram407 : Tree 12 := .close 7 0x61436341614061b0b140b4606340
private theorem box27034_7_gram407_checked : box27034_7_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram406_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram407_run (by decide +kernel)

private def box27034_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram406_right.bind (run row27034Orientation.signs 3 0x643163406140))).map Grid.toRows)
private def box27034_7_gram408_run0 : Option (Grid 12) := box27034_7_gram408_run0Rows.map Grid.ofRows
private theorem box27034_7_gram408_run0_eq : (box27034_7_gram406_right.bind (run row27034Orientation.signs 3 0x643163406140)) = box27034_7_gram408_run0 := by decide +kernel

private theorem box27034_7_gram408_run : box27034_7_gram406_right.bind (run row27034Orientation.signs 3 0x643163406140) = box27034_7_gram408_run0 :=
  box27034_7_gram408_run0_eq

def box27034_7_gram408 : Tree 12 := .close 3 0x643163406140
private theorem box27034_7_gram408_checked : box27034_7_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram408_run (by decide +kernel)

def box27034_7_gram406 : Tree 12 := .split 7 0x6320321061b021b0b140b460b260 4 6 (-67545793703079) box27034_7_gram407 box27034_7_gram408
private theorem box27034_7_gram406_checked : box27034_7_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram404_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram406_run box27034_7_gram406_left_eq box27034_7_gram406_right_eq box27034_7_gram407_checked box27034_7_gram408_checked

def box27034_7_gram404 : Tree 12 := .split 2 0xb430b310 0 6 (67545793703079) box27034_7_gram405 box27034_7_gram406
private theorem box27034_7_gram404_checked : box27034_7_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram403_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram404_run box27034_7_gram404_left_eq box27034_7_gram404_right_eq box27034_7_gram405_checked box27034_7_gram406_checked

private def box27034_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram403_right.bind (run row27034Orientation.signs 21 0x30b663b460b4b36464b3b463631063b4b463614363b4b46363b4b46361b063b4b143b31063b0b430b120))).map Grid.toRows)
private def box27034_7_gram409_run0 : Option (Grid 12) := box27034_7_gram409_run0Rows.map Grid.ofRows
private theorem box27034_7_gram409_run0_eq : (box27034_7_gram403_right.bind (run row27034Orientation.signs 21 0x30b663b460b4b36464b3b463631063b4b463614363b4b46363b4b46361b063b4b143b31063b0b430b120)) = box27034_7_gram409_run0 := by decide +kernel

private theorem box27034_7_gram409_run : box27034_7_gram403_right.bind (run row27034Orientation.signs 21 0x30b663b460b4b36464b3b463631063b4b463614363b4b46363b4b46361b063b4b143b31063b0b430b120) = box27034_7_gram409_run0 :=
  box27034_7_gram409_run0_eq

def box27034_7_gram409 : Tree 12 := .close 21 0x30b663b460b4b36464b3b463631063b4b463614363b4b46363b4b46361b063b4b143b31063b0b430b120
private theorem box27034_7_gram409_checked : box27034_7_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram409_run (by decide +kernel)

def box27034_7_gram403 : Tree 12 := .split 0 0x0 0 11 (159543174838146) box27034_7_gram404 box27034_7_gram409
private theorem box27034_7_gram403_checked : box27034_7_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram339_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram403_run box27034_7_gram403_left_eq box27034_7_gram403_right_eq box27034_7_gram404_checked box27034_7_gram409_checked

def box27034_7_gram339 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box27034_7_gram340 box27034_7_gram403
theorem box27034_7_gram339_checked : box27034_7_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram338_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram339_run box27034_7_gram339_left_eq box27034_7_gram339_right_eq box27034_7_gram340_checked box27034_7_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
