module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram273_run : box27686_22_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram272_left

private def box27686_22_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram272_left 0 0 1 7 (-71131076820884) false).map Grid.toRows)
private def box27686_22_gram273_left : Option (Grid 12) := box27686_22_gram273_leftRows.map Grid.ofRows
private theorem box27686_22_gram273_left_eq : splitChild? row27686Orientation.signs box27686_22_gram272_left 0 0 1 7 (-71131076820884) false = box27686_22_gram273_left := by decide +kernel

private def box27686_22_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram272_left 0 0 1 7 (-71131076820884) true).map Grid.toRows)
private def box27686_22_gram273_right : Option (Grid 12) := box27686_22_gram273_rightRows.map Grid.ofRows
private theorem box27686_22_gram273_right_eq : splitChild? row27686Orientation.signs box27686_22_gram272_left 0 0 1 7 (-71131076820884) true = box27686_22_gram273_right := by decide +kernel

private theorem box27686_22_gram274_run : box27686_22_gram273_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram273_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram273_left

private def box27686_22_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram273_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram274_left : Option (Grid 12) := box27686_22_gram274_leftRows.map Grid.ofRows
private theorem box27686_22_gram274_left_eq : splitChild? row27686Orientation.signs box27686_22_gram273_left 0 0 1 10 (71131076820883) false = box27686_22_gram274_left := by decide +kernel

private def box27686_22_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram273_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram274_right : Option (Grid 12) := box27686_22_gram274_rightRows.map Grid.ofRows
private theorem box27686_22_gram274_right_eq : splitChild? row27686Orientation.signs box27686_22_gram273_left 0 0 1 10 (71131076820883) true = box27686_22_gram274_right := by decide +kernel

private theorem box27686_22_gram275_run : box27686_22_gram274_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram274_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram274_left

private def box27686_22_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram274_left 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram275_left : Option (Grid 12) := box27686_22_gram275_leftRows.map Grid.ofRows
private theorem box27686_22_gram275_left_eq : splitChild? row27686Orientation.signs box27686_22_gram274_left 0 0 3 7 (-52682235074837) false = box27686_22_gram275_left := by decide +kernel

private def box27686_22_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram274_left 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram275_right : Option (Grid 12) := box27686_22_gram275_rightRows.map Grid.ofRows
private theorem box27686_22_gram275_right_eq : splitChild? row27686Orientation.signs box27686_22_gram274_left 0 0 3 7 (-52682235074837) true = box27686_22_gram275_right := by decide +kernel

private def box27686_22_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram275_left.bind (run row27686Orientation.signs 3 0x439191749731))).map Grid.toRows)
private def box27686_22_gram276_run0 : Option (Grid 12) := box27686_22_gram276_run0Rows.map Grid.ofRows
private theorem box27686_22_gram276_run0_eq : (box27686_22_gram275_left.bind (run row27686Orientation.signs 3 0x439191749731)) = box27686_22_gram276_run0 := by decide +kernel

private theorem box27686_22_gram276_run : box27686_22_gram275_left.bind (run row27686Orientation.signs 3 0x439191749731) = box27686_22_gram276_run0 :=
  box27686_22_gram276_run0_eq

private def box27686_22_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram276_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram276_left : Option (Grid 12) := box27686_22_gram276_leftRows.map Grid.ofRows
private theorem box27686_22_gram276_left_eq : splitChild? row27686Orientation.signs box27686_22_gram276_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram276_left := by decide +kernel

private def box27686_22_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram276_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram276_right : Option (Grid 12) := box27686_22_gram276_rightRows.map Grid.ofRows
private theorem box27686_22_gram276_right_eq : splitChild? row27686Orientation.signs box27686_22_gram276_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram276_right := by decide +kernel

private def box27686_22_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram276_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_22_gram277_run0 : Option (Grid 12) := box27686_22_gram277_run0Rows.map Grid.ofRows
private theorem box27686_22_gram277_run0_eq : (box27686_22_gram276_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_22_gram277_run0 := by decide +kernel

private theorem box27686_22_gram277_run : box27686_22_gram276_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_22_gram277_run0 :=
  box27686_22_gram277_run0_eq

def box27686_22_gram277 : Tree 12 := .close 1 0x7341
private theorem box27686_22_gram277_checked : box27686_22_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram277_run (by decide +kernel)

private def box27686_22_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram276_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_22_gram278_run0 : Option (Grid 12) := box27686_22_gram278_run0Rows.map Grid.ofRows
private theorem box27686_22_gram278_run0_eq : (box27686_22_gram276_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_22_gram278_run0 := by decide +kernel

private theorem box27686_22_gram278_run : box27686_22_gram276_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_22_gram278_run0 :=
  box27686_22_gram278_run0_eq

def box27686_22_gram278 : Tree 12 := .close 1 0x7341
private theorem box27686_22_gram278_checked : box27686_22_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram278_run (by decide +kernel)

def box27686_22_gram276 : Tree 12 := .split 3 0x439191749731 1 7 (-93948630028777) box27686_22_gram277 box27686_22_gram278
private theorem box27686_22_gram276_checked : box27686_22_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram276_run box27686_22_gram276_left_eq box27686_22_gram276_right_eq box27686_22_gram277_checked box27686_22_gram278_checked

private theorem box27686_22_gram279_run : box27686_22_gram275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram275_right

private def box27686_22_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram275_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram279_left : Option (Grid 12) := box27686_22_gram279_leftRows.map Grid.ofRows
private theorem box27686_22_gram279_left_eq : splitChild? row27686Orientation.signs box27686_22_gram275_right 0 0 1 7 (-93948630028777) false = box27686_22_gram279_left := by decide +kernel

private def box27686_22_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram275_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram279_right : Option (Grid 12) := box27686_22_gram279_rightRows.map Grid.ofRows
private theorem box27686_22_gram279_right_eq : splitChild? row27686Orientation.signs box27686_22_gram275_right 0 0 1 7 (-93948630028777) true = box27686_22_gram279_right := by decide +kernel

private def box27686_22_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram279_left.bind (run row27686Orientation.signs 9 0x9173974191739741917487a3a37197317031))).map Grid.toRows)
private def box27686_22_gram280_run0 : Option (Grid 12) := box27686_22_gram280_run0Rows.map Grid.ofRows
private theorem box27686_22_gram280_run0_eq : (box27686_22_gram279_left.bind (run row27686Orientation.signs 9 0x9173974191739741917487a3a37197317031)) = box27686_22_gram280_run0 := by decide +kernel

private theorem box27686_22_gram280_run : box27686_22_gram279_left.bind (run row27686Orientation.signs 9 0x9173974191739741917487a3a37197317031) = box27686_22_gram280_run0 :=
  box27686_22_gram280_run0_eq

private def box27686_22_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram280_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram280_left : Option (Grid 12) := box27686_22_gram280_leftRows.map Grid.ofRows
private theorem box27686_22_gram280_left_eq : splitChild? row27686Orientation.signs box27686_22_gram280_run0 0 0 1 10 (48313523612990) false = box27686_22_gram280_left := by decide +kernel

private def box27686_22_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram280_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram280_right : Option (Grid 12) := box27686_22_gram280_rightRows.map Grid.ofRows
private theorem box27686_22_gram280_right_eq : splitChild? row27686Orientation.signs box27686_22_gram280_run0 0 0 1 10 (48313523612990) true = box27686_22_gram280_right := by decide +kernel

private def box27686_22_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram280_left.bind (run row27686Orientation.signs 23 0x80748493807398a1809184714371734170949174a983978387a143819871a941974184a79173817387a1a4719741))).map Grid.toRows)
private def box27686_22_gram281_run0 : Option (Grid 12) := box27686_22_gram281_run0Rows.map Grid.ofRows
private theorem box27686_22_gram281_run0_eq : (box27686_22_gram280_left.bind (run row27686Orientation.signs 23 0x80748493807398a1809184714371734170949174a983978387a143819871a941974184a79173817387a1a4719741)) = box27686_22_gram281_run0 := by decide +kernel

private theorem box27686_22_gram281_run : box27686_22_gram280_left.bind (run row27686Orientation.signs 23 0x80748493807398a1809184714371734170949174a983978387a143819871a941974184a79173817387a1a4719741) = box27686_22_gram281_run0 :=
  box27686_22_gram281_run0_eq

def box27686_22_gram281 : Tree 12 := .close 23 0x80748493807398a1809184714371734170949174a983978387a143819871a941974184a79173817387a1a4719741
private theorem box27686_22_gram281_checked : box27686_22_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram281_run (by decide +kernel)

private def box27686_22_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram280_right.bind (run row27686Orientation.signs 27 0x80748493708387a1847170319840809484938173807387a184a1987184714371734184a5437585739173817387a175a154a1a4719741))).map Grid.toRows)
private def box27686_22_gram282_run0 : Option (Grid 12) := box27686_22_gram282_run0Rows.map Grid.ofRows
private theorem box27686_22_gram282_run0_eq : (box27686_22_gram280_right.bind (run row27686Orientation.signs 27 0x80748493708387a1847170319840809484938173807387a184a1987184714371734184a5437585739173817387a175a154a1a4719741)) = box27686_22_gram282_run0 := by decide +kernel

private theorem box27686_22_gram282_run : box27686_22_gram280_right.bind (run row27686Orientation.signs 27 0x80748493708387a1847170319840809484938173807387a184a1987184714371734184a5437585739173817387a175a154a1a4719741) = box27686_22_gram282_run0 :=
  box27686_22_gram282_run0_eq

def box27686_22_gram282 : Tree 12 := .close 27 0x80748493708387a1847170319840809484938173807387a184a1987184714371734184a5437585739173817387a175a154a1a4719741
private theorem box27686_22_gram282_checked : box27686_22_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram282_run (by decide +kernel)

def box27686_22_gram280 : Tree 12 := .split 9 0x9173974191739741917487a3a37197317031 1 10 (48313523612990) box27686_22_gram281 box27686_22_gram282
private theorem box27686_22_gram280_checked : box27686_22_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram280_run box27686_22_gram280_left_eq box27686_22_gram280_right_eq box27686_22_gram281_checked box27686_22_gram282_checked

private def box27686_22_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram279_right.bind (run row27686Orientation.signs 32 0x8174849387a14371718481748493437187a1439198409174849397839871847181738073703287a143818471327084a7817387a19741917487a3a471a37197317031))).map Grid.toRows)
private def box27686_22_gram283_run0 : Option (Grid 12) := box27686_22_gram283_run0Rows.map Grid.ofRows
private theorem box27686_22_gram283_run0_eq : (box27686_22_gram279_right.bind (run row27686Orientation.signs 32 0x8174849387a14371718481748493437187a1439198409174849397839871847181738073703287a143818471327084a7817387a19741917487a3a471a37197317031)) = box27686_22_gram283_run0 := by decide +kernel

private def box27686_22_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram283_run0.bind (run row27686Orientation.signs 1 0x8174))).map Grid.toRows)
private def box27686_22_gram283_run32 : Option (Grid 12) := box27686_22_gram283_run32Rows.map Grid.ofRows
private theorem box27686_22_gram283_run32_eq : (box27686_22_gram283_run0.bind (run row27686Orientation.signs 1 0x8174)) = box27686_22_gram283_run32 := by decide +kernel

private theorem box27686_22_gram283_run : box27686_22_gram279_right.bind (run row27686Orientation.signs 33 0x8174849387a14371718481748493437187a1439198409174849397839871847181738073703287a143818471327084a7817387a19741917487a3a471a37197317031) = box27686_22_gram283_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8174849387a14371718481748493437187a1439198409174849397839871847181738073703287a143818471327084a7817387a19741917487a3a471a37197317031 box27686_22_gram283_run0_eq (box27686_22_gram283_run32_eq)

def box27686_22_gram283 : Tree 12 := .close 33 0x8174849387a14371718481748493437187a1439198409174849397839871847181738073703287a143818471327084a7817387a19741917487a3a471a37197317031
private theorem box27686_22_gram283_checked : box27686_22_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram283_run (by decide +kernel)

def box27686_22_gram279 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram280 box27686_22_gram283
private theorem box27686_22_gram279_checked : box27686_22_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram275_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram279_run box27686_22_gram279_left_eq box27686_22_gram279_right_eq box27686_22_gram280_checked box27686_22_gram283_checked

def box27686_22_gram275 : Tree 12 := .split 0 0x0 3 7 (-52682235074837) box27686_22_gram276 box27686_22_gram279
private theorem box27686_22_gram275_checked : box27686_22_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram275_run box27686_22_gram275_left_eq box27686_22_gram275_right_eq box27686_22_gram276_checked box27686_22_gram279_checked

private theorem box27686_22_gram284_run : box27686_22_gram274_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram274_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram274_right

private def box27686_22_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram274_right 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram284_left : Option (Grid 12) := box27686_22_gram284_leftRows.map Grid.ofRows
private theorem box27686_22_gram284_left_eq : splitChild? row27686Orientation.signs box27686_22_gram274_right 0 0 3 7 (-52682235074837) false = box27686_22_gram284_left := by decide +kernel

private def box27686_22_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram274_right 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram284_right : Option (Grid 12) := box27686_22_gram284_rightRows.map Grid.ofRows
private theorem box27686_22_gram284_right_eq : splitChild? row27686Orientation.signs box27686_22_gram274_right 0 0 3 7 (-52682235074837) true = box27686_22_gram284_right := by decide +kernel

private theorem box27686_22_gram285_run : box27686_22_gram284_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram284_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram284_left

private def box27686_22_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram284_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram285_left : Option (Grid 12) := box27686_22_gram285_leftRows.map Grid.ofRows
private theorem box27686_22_gram285_left_eq : splitChild? row27686Orientation.signs box27686_22_gram284_left 0 0 1 10 (93948630028776) false = box27686_22_gram285_left := by decide +kernel

private def box27686_22_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram284_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram285_right : Option (Grid 12) := box27686_22_gram285_rightRows.map Grid.ofRows
private theorem box27686_22_gram285_right_eq : splitChild? row27686Orientation.signs box27686_22_gram284_left 0 0 1 10 (93948630028776) true = box27686_22_gram285_right := by decide +kernel

private def box27686_22_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram285_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram286_run0 : Option (Grid 12) := box27686_22_gram286_run0Rows.map Grid.ofRows
private theorem box27686_22_gram286_run0_eq : (box27686_22_gram285_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram286_run0 := by decide +kernel

private theorem box27686_22_gram286_run : box27686_22_gram285_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram286_run0 :=
  box27686_22_gram286_run0_eq

private def box27686_22_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram286_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram286_left : Option (Grid 12) := box27686_22_gram286_leftRows.map Grid.ofRows
private theorem box27686_22_gram286_left_eq : splitChild? row27686Orientation.signs box27686_22_gram286_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram286_left := by decide +kernel

private def box27686_22_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram286_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram286_right : Option (Grid 12) := box27686_22_gram286_rightRows.map Grid.ofRows
private theorem box27686_22_gram286_right_eq : splitChild? row27686Orientation.signs box27686_22_gram286_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram286_right := by decide +kernel

private def box27686_22_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram286_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_22_gram287_run0 : Option (Grid 12) := box27686_22_gram287_run0Rows.map Grid.ofRows
private theorem box27686_22_gram287_run0_eq : (box27686_22_gram286_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_22_gram287_run0 := by decide +kernel

private theorem box27686_22_gram287_run : box27686_22_gram286_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_22_gram287_run0 :=
  box27686_22_gram287_run0_eq

def box27686_22_gram287 : Tree 12 := .close 1 0x7341
private theorem box27686_22_gram287_checked : box27686_22_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram287_run (by decide +kernel)

private def box27686_22_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram286_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_22_gram288_run0 : Option (Grid 12) := box27686_22_gram288_run0Rows.map Grid.ofRows
private theorem box27686_22_gram288_run0_eq : (box27686_22_gram286_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_22_gram288_run0 := by decide +kernel

private theorem box27686_22_gram288_run : box27686_22_gram286_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_22_gram288_run0 :=
  box27686_22_gram288_run0_eq

def box27686_22_gram288 : Tree 12 := .close 1 0x7341
private theorem box27686_22_gram288_checked : box27686_22_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram288_run (by decide +kernel)

def box27686_22_gram286 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93948630028777) box27686_22_gram287 box27686_22_gram288
private theorem box27686_22_gram286_checked : box27686_22_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram286_run box27686_22_gram286_left_eq box27686_22_gram286_right_eq box27686_22_gram287_checked box27686_22_gram288_checked

private def box27686_22_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram285_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram289_run0 : Option (Grid 12) := box27686_22_gram289_run0Rows.map Grid.ofRows
private theorem box27686_22_gram289_run0_eq : (box27686_22_gram285_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471)) = box27686_22_gram289_run0 := by decide +kernel

private theorem box27686_22_gram289_run : box27686_22_gram285_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471) = box27686_22_gram289_run0 :=
  box27686_22_gram289_run0_eq

def box27686_22_gram289 : Tree 12 := .close 7 0x317443717341437575a154a1a471
private theorem box27686_22_gram289_checked : box27686_22_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram289_run (by decide +kernel)

def box27686_22_gram285 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram286 box27686_22_gram289
private theorem box27686_22_gram285_checked : box27686_22_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram285_run box27686_22_gram285_left_eq box27686_22_gram285_right_eq box27686_22_gram286_checked box27686_22_gram289_checked

private theorem box27686_22_gram290_run : box27686_22_gram284_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram284_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram284_right

private def box27686_22_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram284_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram290_left : Option (Grid 12) := box27686_22_gram290_leftRows.map Grid.ofRows
private theorem box27686_22_gram290_left_eq : splitChild? row27686Orientation.signs box27686_22_gram284_right 0 0 1 10 (93948630028776) false = box27686_22_gram290_left := by decide +kernel

private def box27686_22_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram284_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram290_right : Option (Grid 12) := box27686_22_gram290_rightRows.map Grid.ofRows
private theorem box27686_22_gram290_right_eq : splitChild? row27686Orientation.signs box27686_22_gram284_right 0 0 1 10 (93948630028776) true = box27686_22_gram290_right := by decide +kernel

private def box27686_22_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram290_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram291_run0 : Option (Grid 12) := box27686_22_gram291_run0Rows.map Grid.ofRows
private theorem box27686_22_gram291_run0_eq : (box27686_22_gram290_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_22_gram291_run0 := by decide +kernel

private theorem box27686_22_gram291_run : box27686_22_gram290_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_22_gram291_run0 :=
  box27686_22_gram291_run0_eq

private def box27686_22_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram291_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram291_left : Option (Grid 12) := box27686_22_gram291_leftRows.map Grid.ofRows
private theorem box27686_22_gram291_left_eq : splitChild? row27686Orientation.signs box27686_22_gram291_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram291_left := by decide +kernel

private def box27686_22_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram291_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram291_right : Option (Grid 12) := box27686_22_gram291_rightRows.map Grid.ofRows
private theorem box27686_22_gram291_right_eq : splitChild? row27686Orientation.signs box27686_22_gram291_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram291_right := by decide +kernel

private def box27686_22_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram291_left.bind (run row27686Orientation.signs 13 0x8174849387a198108173807387a17341703187a39143a3714371))).map Grid.toRows)
private def box27686_22_gram292_run0 : Option (Grid 12) := box27686_22_gram292_run0Rows.map Grid.ofRows
private theorem box27686_22_gram292_run0_eq : (box27686_22_gram291_left.bind (run row27686Orientation.signs 13 0x8174849387a198108173807387a17341703187a39143a3714371)) = box27686_22_gram292_run0 := by decide +kernel

private theorem box27686_22_gram292_run : box27686_22_gram291_left.bind (run row27686Orientation.signs 13 0x8174849387a198108173807387a17341703187a39143a3714371) = box27686_22_gram292_run0 :=
  box27686_22_gram292_run0_eq

def box27686_22_gram292 : Tree 12 := .close 13 0x8174849387a198108173807387a17341703187a39143a3714371
private theorem box27686_22_gram292_checked : box27686_22_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram291_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram292_run (by decide +kernel)

private def box27686_22_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram291_right.bind (run row27686Orientation.signs 32 0xa187a18471848174849387a1a47184714371874171848174849387a18471437171848174849387a1847143717184817387a1a481847187418493817387a1984084938173807387a1987184719741734184738173914387a1437173417031))).map Grid.toRows)
private def box27686_22_gram293_run0 : Option (Grid 12) := box27686_22_gram293_run0Rows.map Grid.ofRows
private theorem box27686_22_gram293_run0_eq : (box27686_22_gram291_right.bind (run row27686Orientation.signs 32 0xa187a18471848174849387a1a47184714371874171848174849387a18471437171848174849387a1847143717184817387a1a481847187418493817387a1984084938173807387a1987184719741734184738173914387a1437173417031)) = box27686_22_gram293_run0 := by decide +kernel

private def box27686_22_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram293_run0.bind (run row27686Orientation.signs 15 0xa187a18471848174849387a1a47184714371874171848174849387a18471))).map Grid.toRows)
private def box27686_22_gram293_run32 : Option (Grid 12) := box27686_22_gram293_run32Rows.map Grid.ofRows
private theorem box27686_22_gram293_run32_eq : (box27686_22_gram293_run0.bind (run row27686Orientation.signs 15 0xa187a18471848174849387a1a47184714371874171848174849387a18471)) = box27686_22_gram293_run32 := by decide +kernel

private theorem box27686_22_gram293_run : box27686_22_gram291_right.bind (run row27686Orientation.signs 47 0xa187a18471848174849387a1a47184714371874171848174849387a18471437171848174849387a1847143717184817387a1a481847187418493817387a1984084938173807387a1987184719741734184738173914387a1437173417031) = box27686_22_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa187a18471848174849387a1a47184714371874171848174849387a18471437171848174849387a1847143717184817387a1a481847187418493817387a1984084938173807387a1987184719741734184738173914387a1437173417031 box27686_22_gram293_run0_eq (box27686_22_gram293_run32_eq)

def box27686_22_gram293 : Tree 12 := .close 47 0xa187a18471848174849387a1a47184714371874171848174849387a18471437171848174849387a1847143717184817387a1a481847187418493817387a1984084938173807387a1987184719741734184738173914387a1437173417031
private theorem box27686_22_gram293_checked : box27686_22_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram291_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram293_run (by decide +kernel)

def box27686_22_gram291 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-93948630028777) box27686_22_gram292 box27686_22_gram293
private theorem box27686_22_gram291_checked : box27686_22_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram290_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram291_run box27686_22_gram291_left_eq box27686_22_gram291_right_eq box27686_22_gram292_checked box27686_22_gram293_checked

private def box27686_22_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram290_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram294_run0 : Option (Grid 12) := box27686_22_gram294_run0Rows.map Grid.ofRows
private theorem box27686_22_gram294_run0_eq : (box27686_22_gram290_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram294_run0 := by decide +kernel

private theorem box27686_22_gram294_run : box27686_22_gram290_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram294_run0 :=
  box27686_22_gram294_run0_eq

private def box27686_22_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram294_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram294_left : Option (Grid 12) := box27686_22_gram294_leftRows.map Grid.ofRows
private theorem box27686_22_gram294_left_eq : splitChild? row27686Orientation.signs box27686_22_gram294_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram294_left := by decide +kernel

private def box27686_22_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram294_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram294_right : Option (Grid 12) := box27686_22_gram294_rightRows.map Grid.ofRows
private theorem box27686_22_gram294_right_eq : splitChild? row27686Orientation.signs box27686_22_gram294_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram294_right := by decide +kernel

private def box27686_22_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram294_left.bind (run row27686Orientation.signs 22 0xa940a09187938493a98398739173987197319740a07387a19741a0417031403187a39143a471a37143717341))).map Grid.toRows)
private def box27686_22_gram295_run0 : Option (Grid 12) := box27686_22_gram295_run0Rows.map Grid.ofRows
private theorem box27686_22_gram295_run0_eq : (box27686_22_gram294_left.bind (run row27686Orientation.signs 22 0xa940a09187938493a98398739173987197319740a07387a19741a0417031403187a39143a471a37143717341)) = box27686_22_gram295_run0 := by decide +kernel

private theorem box27686_22_gram295_run : box27686_22_gram294_left.bind (run row27686Orientation.signs 22 0xa940a09187938493a98398739173987197319740a07387a19741a0417031403187a39143a471a37143717341) = box27686_22_gram295_run0 :=
  box27686_22_gram295_run0_eq

private def box27686_22_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram295_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram295_left : Option (Grid 12) := box27686_22_gram295_leftRows.map Grid.ofRows
private theorem box27686_22_gram295_left_eq : splitChild? row27686Orientation.signs box27686_22_gram295_run0 0 0 1 10 (105357406632722) false = box27686_22_gram295_left := by decide +kernel

private def box27686_22_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram295_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram295_right : Option (Grid 12) := box27686_22_gram295_rightRows.map Grid.ofRows
private theorem box27686_22_gram295_right_eq : splitChild? row27686Orientation.signs box27686_22_gram295_run0 0 0 1 10 (105357406632722) true = box27686_22_gram295_right := by decide +kernel

private def box27686_22_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram295_left.bind (run row27686Orientation.signs 3 0x71a8817487a1))).map Grid.toRows)
private def box27686_22_gram296_run0 : Option (Grid 12) := box27686_22_gram296_run0Rows.map Grid.ofRows
private theorem box27686_22_gram296_run0_eq : (box27686_22_gram295_left.bind (run row27686Orientation.signs 3 0x71a8817487a1)) = box27686_22_gram296_run0 := by decide +kernel

private theorem box27686_22_gram296_run : box27686_22_gram295_left.bind (run row27686Orientation.signs 3 0x71a8817487a1) = box27686_22_gram296_run0 :=
  box27686_22_gram296_run0_eq

def box27686_22_gram296 : Tree 12 := .close 3 0x71a8817487a1
private theorem box27686_22_gram296_checked : box27686_22_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram296_run (by decide +kernel)

private def box27686_22_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram295_right.bind (run row27686Orientation.signs 23 0x81a77184817487a38793974073a884a7a38787a38793a3417031a490a940974073a890a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_22_gram297_run0 : Option (Grid 12) := box27686_22_gram297_run0Rows.map Grid.ofRows
private theorem box27686_22_gram297_run0_eq : (box27686_22_gram295_right.bind (run row27686Orientation.signs 23 0x81a77184817487a38793974073a884a7a38787a38793a3417031a490a940974073a890a3a983a471a371a341a041)) = box27686_22_gram297_run0 := by decide +kernel

private theorem box27686_22_gram297_run : box27686_22_gram295_right.bind (run row27686Orientation.signs 23 0x81a77184817487a38793974073a884a7a38787a38793a3417031a490a940974073a890a3a983a471a371a341a041) = box27686_22_gram297_run0 :=
  box27686_22_gram297_run0_eq

def box27686_22_gram297 : Tree 12 := .close 23 0x81a77184817487a38793974073a884a7a38787a38793a3417031a490a940974073a890a3a983a471a371a341a041
private theorem box27686_22_gram297_checked : box27686_22_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram297_run (by decide +kernel)

def box27686_22_gram295 : Tree 12 := .split 22 0xa940a09187938493a98398739173987197319740a07387a19741a0417031403187a39143a471a37143717341 1 10 (105357406632722) box27686_22_gram296 box27686_22_gram297
private theorem box27686_22_gram295_checked : box27686_22_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram295_run box27686_22_gram295_left_eq box27686_22_gram295_right_eq box27686_22_gram296_checked box27686_22_gram297_checked

private def box27686_22_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram294_right.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217321303210217332102173321021732130327073417031))).map Grid.toRows)
private def box27686_22_gram298_run0 : Option (Grid 12) := box27686_22_gram298_run0Rows.map Grid.ofRows
private theorem box27686_22_gram298_run0_eq : (box27686_22_gram294_right.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217321303210217332102173321021732130327073417031)) = box27686_22_gram298_run0 := by decide +kernel

private theorem box27686_22_gram298_run : box27686_22_gram294_right.bind (run row27686Orientation.signs 27 0x217321303210217321303210217321303210217321303210217321303210217321303210217332102173321021732130327073417031) = box27686_22_gram298_run0 :=
  box27686_22_gram298_run0_eq

private def box27686_22_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram298_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram298_left : Option (Grid 12) := box27686_22_gram298_leftRows.map Grid.ofRows
private theorem box27686_22_gram298_left_eq : splitChild? row27686Orientation.signs box27686_22_gram298_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram298_left := by decide +kernel

private def box27686_22_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram298_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram298_right : Option (Grid 12) := box27686_22_gram298_rightRows.map Grid.ofRows
private theorem box27686_22_gram298_right_eq : splitChild? row27686Orientation.signs box27686_22_gram298_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram298_right := by decide +kernel

private def box27686_22_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram298_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_22_gram299_run0 : Option (Grid 12) := box27686_22_gram299_run0Rows.map Grid.ofRows
private theorem box27686_22_gram299_run0_eq : (box27686_22_gram298_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_22_gram299_run0 := by decide +kernel

private theorem box27686_22_gram299_run : box27686_22_gram298_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_22_gram299_run0 :=
  box27686_22_gram299_run0_eq

def box27686_22_gram299 : Tree 12 := .close 2 0x31744371
private theorem box27686_22_gram299_checked : box27686_22_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram299_run (by decide +kernel)

private def box27686_22_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram298_right.bind (run row27686Orientation.signs 32 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b9987392738273527321737692967263526152763270329740213092103210879392735273917321736352703298719731974091402130632032105273217390436052703253719741703140312130321087a375a3527321735073914375a1a371537143717341703121303210))).map Grid.toRows)
private def box27686_22_gram300_run0 : Option (Grid 12) := box27686_22_gram300_run0Rows.map Grid.ofRows
private theorem box27686_22_gram300_run0_eq : (box27686_22_gram298_right.bind (run row27686Orientation.signs 32 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b9987392738273527321737692967263526152763270329740213092103210879392735273917321736352703298719731974091402130632032105273217390436052703253719741703140312130321087a375a3527321735073914375a1a371537143717341703121303210)) = box27686_22_gram300_run0 := by decide +kernel

private def box27686_22_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram300_run0.bind (run row27686Orientation.signs 32 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b99873927382735273217376929672635261527632703297402130921032108793927352739173217363527032))).map Grid.toRows)
private def box27686_22_gram300_run32 : Option (Grid 12) := box27686_22_gram300_run32Rows.map Grid.ofRows
private theorem box27686_22_gram300_run32_eq : (box27686_22_gram300_run0.bind (run row27686Orientation.signs 32 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b99873927382735273217376929672635261527632703297402130921032108793927352739173217363527032)) = box27686_22_gram300_run32 := by decide +kernel

private def box27686_22_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram300_run32.bind (run row27686Orientation.signs 16 0x87628732769196719761826176906190974086b996b898b69873967391737692))).map Grid.toRows)
private def box27686_22_gram300_run64 : Option (Grid 12) := box27686_22_gram300_run64Rows.map Grid.ofRows
private theorem box27686_22_gram300_run64_eq : (box27686_22_gram300_run32.bind (run row27686Orientation.signs 16 0x87628732769196719761826176906190974086b996b898b69873967391737692)) = box27686_22_gram300_run64 := by decide +kernel

private theorem box27686_22_gram300_run : box27686_22_gram298_right.bind (run row27686Orientation.signs 80 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b9987392738273527321737692967263526152763270329740213092103210879392735273917321736352703298719731974091402130632032105273217390436052703253719741703140312130321087a375a3527321735073914375a1a371537143717341703121303210) = box27686_22_gram300_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b9987392738273527321737692967263526152763270329740213092103210879392735273917321736352703298719731974091402130632032105273217390436052703253719741703140312130321087a375a3527321735073914375a1a371537143717341703121303210 box27686_22_gram300_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b99873927382735273217376929672635261527632703297402130921032108793927352739173217363527032 box27686_22_gram300_run32_eq (box27686_22_gram300_run64_eq))

def box27686_22_gram300 : Tree 12 := .close 80 0x87628732769196719761826176906190974086b996b898b6987396739173769260726352763270328621632197402130321086b9987392738273527321737692967263526152763270329740213092103210879392735273917321736352703298719731974091402130632032105273217390436052703253719741703140312130321087a375a3527321735073914375a1a371537143717341703121303210
private theorem box27686_22_gram300_checked : box27686_22_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram300_run (by decide +kernel)

def box27686_22_gram298 : Tree 12 := .split 27 0x217321303210217321303210217321303210217321303210217321303210217321303210217332102173321021732130327073417031 1 7 (-82539853424831) box27686_22_gram299 box27686_22_gram300
private theorem box27686_22_gram298_checked : box27686_22_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram298_run box27686_22_gram298_left_eq box27686_22_gram298_right_eq box27686_22_gram299_checked box27686_22_gram300_checked

def box27686_22_gram294 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93948630028777) box27686_22_gram295 box27686_22_gram298
private theorem box27686_22_gram294_checked : box27686_22_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram290_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram294_run box27686_22_gram294_left_eq box27686_22_gram294_right_eq box27686_22_gram295_checked box27686_22_gram298_checked

def box27686_22_gram290 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram291 box27686_22_gram294
private theorem box27686_22_gram290_checked : box27686_22_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram290_run box27686_22_gram290_left_eq box27686_22_gram290_right_eq box27686_22_gram291_checked box27686_22_gram294_checked

def box27686_22_gram284 : Tree 12 := .split 0 0x0 3 7 (-52682235074837) box27686_22_gram285 box27686_22_gram290
private theorem box27686_22_gram284_checked : box27686_22_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram284_run box27686_22_gram284_left_eq box27686_22_gram284_right_eq box27686_22_gram285_checked box27686_22_gram290_checked

def box27686_22_gram274 : Tree 12 := .split 0 0x0 1 10 (71131076820883) box27686_22_gram275 box27686_22_gram284
private theorem box27686_22_gram274_checked : box27686_22_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram274_run box27686_22_gram274_left_eq box27686_22_gram274_right_eq box27686_22_gram275_checked box27686_22_gram284_checked

private def box27686_22_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram273_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031))).map Grid.toRows)
private def box27686_22_gram301_run0 : Option (Grid 12) := box27686_22_gram301_run0Rows.map Grid.ofRows
private theorem box27686_22_gram301_run0_eq : (box27686_22_gram273_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031)) = box27686_22_gram301_run0 := by decide +kernel

private theorem box27686_22_gram301_run : box27686_22_gram273_right.bind (run row27686Orientation.signs 6 0x213070323270703232707031) = box27686_22_gram301_run0 :=
  box27686_22_gram301_run0_eq

private def box27686_22_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_run0 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram301_left : Option (Grid 12) := box27686_22_gram301_leftRows.map Grid.ofRows
private theorem box27686_22_gram301_left_eq : splitChild? row27686Orientation.signs box27686_22_gram301_run0 0 0 1 10 (71131076820883) false = box27686_22_gram301_left := by decide +kernel

private def box27686_22_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_run0 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram301_right : Option (Grid 12) := box27686_22_gram301_rightRows.map Grid.ofRows
private theorem box27686_22_gram301_right_eq : splitChild? row27686Orientation.signs box27686_22_gram301_run0 0 0 1 10 (71131076820883) true = box27686_22_gram301_right := by decide +kernel

private theorem box27686_22_gram302_run : box27686_22_gram301_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram301_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram301_left

private def box27686_22_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_left 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram302_left : Option (Grid 12) := box27686_22_gram302_leftRows.map Grid.ofRows
private theorem box27686_22_gram302_left_eq : splitChild? row27686Orientation.signs box27686_22_gram301_left 0 0 3 7 (-52682235074837) false = box27686_22_gram302_left := by decide +kernel

private def box27686_22_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_left 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram302_right : Option (Grid 12) := box27686_22_gram302_rightRows.map Grid.ofRows
private theorem box27686_22_gram302_right_eq : splitChild? row27686Orientation.signs box27686_22_gram301_left 0 0 3 7 (-52682235074837) true = box27686_22_gram302_right := by decide +kernel

private def box27686_22_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram302_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273))).map Grid.toRows)
private def box27686_22_gram303_run0 : Option (Grid 12) := box27686_22_gram303_run0Rows.map Grid.ofRows
private theorem box27686_22_gram303_run0_eq : (box27686_22_gram302_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273)) = box27686_22_gram303_run0 := by decide +kernel

private theorem box27686_22_gram303_run : box27686_22_gram302_left.bind (run row27686Orientation.signs 10 0x7321213032102173321021732130321021a7a273) = box27686_22_gram303_run0 :=
  box27686_22_gram303_run0_eq

def box27686_22_gram303 : Tree 12 := .close 10 0x7321213032102173321021732130321021a7a273
private theorem box27686_22_gram303_checked : box27686_22_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram303_run (by decide +kernel)

private def box27686_22_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram302_right.bind (run row27686Orientation.signs 32 0x907497839083807398439743407287a184714371427142317031732121309810321084a743a791748173217380737132703287a1a4713271703173212130321021737132213032102173213032102173a37197313270))).map Grid.toRows)
private def box27686_22_gram304_run0 : Option (Grid 12) := box27686_22_gram304_run0Rows.map Grid.ofRows
private theorem box27686_22_gram304_run0_eq : (box27686_22_gram302_right.bind (run row27686Orientation.signs 32 0x907497839083807398439743407287a184714371427142317031732121309810321084a743a791748173217380737132703287a1a4713271703173212130321021737132213032102173213032102173a37197313270)) = box27686_22_gram304_run0 := by decide +kernel

private def box27686_22_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram304_run0.bind (run row27686Orientation.signs 11 0x907497839083807398439743407287a1847143714271))).map Grid.toRows)
private def box27686_22_gram304_run32 : Option (Grid 12) := box27686_22_gram304_run32Rows.map Grid.ofRows
private theorem box27686_22_gram304_run32_eq : (box27686_22_gram304_run0.bind (run row27686Orientation.signs 11 0x907497839083807398439743407287a1847143714271)) = box27686_22_gram304_run32 := by decide +kernel

private theorem box27686_22_gram304_run : box27686_22_gram302_right.bind (run row27686Orientation.signs 43 0x907497839083807398439743407287a184714371427142317031732121309810321084a743a791748173217380737132703287a1a4713271703173212130321021737132213032102173213032102173a37197313270) = box27686_22_gram304_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x907497839083807398439743407287a184714371427142317031732121309810321084a743a791748173217380737132703287a1a4713271703173212130321021737132213032102173213032102173a37197313270 box27686_22_gram304_run0_eq (box27686_22_gram304_run32_eq)

def box27686_22_gram304 : Tree 12 := .close 43 0x907497839083807398439743407287a184714371427142317031732121309810321084a743a791748173217380737132703287a1a4713271703173212130321021737132213032102173213032102173a37197313270
private theorem box27686_22_gram304_checked : box27686_22_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram304_run (by decide +kernel)

def box27686_22_gram302 : Tree 12 := .split 0 0x0 3 7 (-52682235074837) box27686_22_gram303 box27686_22_gram304
private theorem box27686_22_gram302_checked : box27686_22_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram301_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram302_run box27686_22_gram302_left_eq box27686_22_gram302_right_eq box27686_22_gram303_checked box27686_22_gram304_checked

private theorem box27686_22_gram305_run : box27686_22_gram301_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram301_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram301_right

private def box27686_22_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_right 0 0 3 7 (-52682235074837) false).map Grid.toRows)
private def box27686_22_gram305_left : Option (Grid 12) := box27686_22_gram305_leftRows.map Grid.ofRows
private theorem box27686_22_gram305_left_eq : splitChild? row27686Orientation.signs box27686_22_gram301_right 0 0 3 7 (-52682235074837) false = box27686_22_gram305_left := by decide +kernel

private def box27686_22_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram301_right 0 0 3 7 (-52682235074837) true).map Grid.toRows)
private def box27686_22_gram305_right : Option (Grid 12) := box27686_22_gram305_rightRows.map Grid.ofRows
private theorem box27686_22_gram305_right_eq : splitChild? row27686Orientation.signs box27686_22_gram301_right 0 0 3 7 (-52682235074837) true = box27686_22_gram305_right := by decide +kernel

private def box27686_22_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram305_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032))).map Grid.toRows)
private def box27686_22_gram306_run0 : Option (Grid 12) := box27686_22_gram306_run0Rows.map Grid.ofRows
private theorem box27686_22_gram306_run0_eq : (box27686_22_gram305_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032)) = box27686_22_gram306_run0 := by decide +kernel

private theorem box27686_22_gram306_run : box27686_22_gram305_left.bind (run row27686Orientation.signs 8 0x73212130321021733210217332707032) = box27686_22_gram306_run0 :=
  box27686_22_gram306_run0_eq

def box27686_22_gram306 : Tree 12 := .close 8 0x73212130321021733210217332707032
private theorem box27686_22_gram306_checked : box27686_22_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram305_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram306_run (by decide +kernel)

private def box27686_22_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram305_right.bind (run row27686Orientation.signs 23 0x31202173327173212130321021737132327173212130321021737132327173212130321021732130321021733270))).map Grid.toRows)
private def box27686_22_gram307_run0 : Option (Grid 12) := box27686_22_gram307_run0Rows.map Grid.ofRows
private theorem box27686_22_gram307_run0_eq : (box27686_22_gram305_right.bind (run row27686Orientation.signs 23 0x31202173327173212130321021737132327173212130321021737132327173212130321021732130321021733270)) = box27686_22_gram307_run0 := by decide +kernel

private theorem box27686_22_gram307_run : box27686_22_gram305_right.bind (run row27686Orientation.signs 23 0x31202173327173212130321021737132327173212130321021737132327173212130321021732130321021733270) = box27686_22_gram307_run0 :=
  box27686_22_gram307_run0_eq

def box27686_22_gram307 : Tree 12 := .close 23 0x31202173327173212130321021737132327173212130321021737132327173212130321021732130321021733270
private theorem box27686_22_gram307_checked : box27686_22_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram305_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram307_run (by decide +kernel)

def box27686_22_gram305 : Tree 12 := .split 0 0x0 3 7 (-52682235074837) box27686_22_gram306 box27686_22_gram307
private theorem box27686_22_gram305_checked : box27686_22_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram305_run box27686_22_gram305_left_eq box27686_22_gram305_right_eq box27686_22_gram306_checked box27686_22_gram307_checked

def box27686_22_gram301 : Tree 12 := .split 6 0x213070323270703232707031 1 10 (71131076820883) box27686_22_gram302 box27686_22_gram305
private theorem box27686_22_gram301_checked : box27686_22_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram273_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram301_run box27686_22_gram301_left_eq box27686_22_gram301_right_eq box27686_22_gram302_checked box27686_22_gram305_checked

def box27686_22_gram273 : Tree 12 := .split 0 0x0 1 7 (-71131076820884) box27686_22_gram274 box27686_22_gram301
theorem box27686_22_gram273_checked : box27686_22_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram273_run box27686_22_gram273_left_eq box27686_22_gram273_right_eq box27686_22_gram274_checked box27686_22_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
