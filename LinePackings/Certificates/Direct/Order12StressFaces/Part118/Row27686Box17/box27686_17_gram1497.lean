module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1496_left.bind (run row27686Orientation.signs 13 0x21303210213032107032a25121303210213082a7327187317531))).map Grid.toRows)
private def box27686_17_gram1497_run0 : Option (Grid 12) := box27686_17_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1497_run0_eq : (box27686_17_gram1496_left.bind (run row27686Orientation.signs 13 0x21303210213032107032a25121303210213082a7327187317531)) = box27686_17_gram1497_run0 := by decide +kernel

private theorem box27686_17_gram1497_run : box27686_17_gram1496_left.bind (run row27686Orientation.signs 13 0x21303210213032107032a25121303210213082a7327187317531) = box27686_17_gram1497_run0 :=
  box27686_17_gram1497_run0_eq

private def box27686_17_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1497_run0 0 0 3 7 (135255063394464) false).map Grid.toRows)
private def box27686_17_gram1497_left : Option (Grid 12) := box27686_17_gram1497_leftRows.map Grid.ofRows
private theorem box27686_17_gram1497_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1497_run0 0 0 3 7 (135255063394464) false = box27686_17_gram1497_left := by decide +kernel

private def box27686_17_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1497_run0 0 0 3 7 (135255063394464) true).map Grid.toRows)
private def box27686_17_gram1497_right : Option (Grid 12) := box27686_17_gram1497_rightRows.map Grid.ofRows
private theorem box27686_17_gram1497_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1497_run0 0 0 3 7 (135255063394464) true = box27686_17_gram1497_right := by decide +kernel

private def box27686_17_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1497_left.bind (run row27686Orientation.signs 4 0x6320602182737031))).map Grid.toRows)
private def box27686_17_gram1498_run0 : Option (Grid 12) := box27686_17_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1498_run0_eq : (box27686_17_gram1497_left.bind (run row27686Orientation.signs 4 0x6320602182737031)) = box27686_17_gram1498_run0 := by decide +kernel

private theorem box27686_17_gram1498_run : box27686_17_gram1497_left.bind (run row27686Orientation.signs 4 0x6320602182737031) = box27686_17_gram1498_run0 :=
  box27686_17_gram1498_run0_eq

private def box27686_17_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1498_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram1498_left : Option (Grid 12) := box27686_17_gram1498_leftRows.map Grid.ofRows
private theorem box27686_17_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1498_run0 0 0 1 10 (91901038730146) false = box27686_17_gram1498_left := by decide +kernel

private def box27686_17_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1498_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram1498_right : Option (Grid 12) := box27686_17_gram1498_rightRows.map Grid.ofRows
private theorem box27686_17_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1498_run0 0 0 1 10 (91901038730146) true = box27686_17_gram1498_right := by decide +kernel

private def box27686_17_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1498_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983071a884a781a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_17_gram1499_run0 : Option (Grid 12) := box27686_17_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1499_run0_eq : (box27686_17_gram1498_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983071a884a781a7807387a282a1a471a271)) = box27686_17_gram1499_run0 := by decide +kernel

private theorem box27686_17_gram1499_run : box27686_17_gram1498_left.bind (run row27686Orientation.signs 13 0x8174817387a18490983071a884a781a7807387a282a1a471a271) = box27686_17_gram1499_run0 :=
  box27686_17_gram1499_run0_eq

def box27686_17_gram1499 : Tree 12 := .close 13 0x8174817387a18490983071a884a781a7807387a282a1a471a271
private theorem box27686_17_gram1499_checked : box27686_17_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1498_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1499_run (by decide +kernel)

private def box27686_17_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1498_right.bind (run row27686Orientation.signs 26 0x849098409173817387a1408184a08490978340818490984084a78173a0738073765387a1a051a321507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_17_gram1500_run0 : Option (Grid 12) := box27686_17_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1500_run0_eq : (box27686_17_gram1498_right.bind (run row27686Orientation.signs 26 0x849098409173817387a1408184a08490978340818490984084a78173a0738073765387a1a051a321507387a275a182a1a471a271)) = box27686_17_gram1500_run0 := by decide +kernel

private theorem box27686_17_gram1500_run : box27686_17_gram1498_right.bind (run row27686Orientation.signs 26 0x849098409173817387a1408184a08490978340818490984084a78173a0738073765387a1a051a321507387a275a182a1a471a271) = box27686_17_gram1500_run0 :=
  box27686_17_gram1500_run0_eq

private def box27686_17_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1500_run0 0 0 1 7 (-69158710741339) false).map Grid.toRows)
private def box27686_17_gram1500_left : Option (Grid 12) := box27686_17_gram1500_leftRows.map Grid.ofRows
private theorem box27686_17_gram1500_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1500_run0 0 0 1 7 (-69158710741339) false = box27686_17_gram1500_left := by decide +kernel

private def box27686_17_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1500_run0 0 0 1 7 (-69158710741339) true).map Grid.toRows)
private def box27686_17_gram1500_right : Option (Grid 12) := box27686_17_gram1500_rightRows.map Grid.ofRows
private theorem box27686_17_gram1500_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1500_run0 0 0 1 7 (-69158710741339) true = box27686_17_gram1500_right := by decide +kernel

private def box27686_17_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1500_left.bind (run row27686Orientation.signs 4 0x8174817387a18731))).map Grid.toRows)
private def box27686_17_gram1501_run0 : Option (Grid 12) := box27686_17_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1501_run0_eq : (box27686_17_gram1500_left.bind (run row27686Orientation.signs 4 0x8174817387a18731)) = box27686_17_gram1501_run0 := by decide +kernel

private theorem box27686_17_gram1501_run : box27686_17_gram1500_left.bind (run row27686Orientation.signs 4 0x8174817387a18731) = box27686_17_gram1501_run0 :=
  box27686_17_gram1501_run0_eq

def box27686_17_gram1501 : Tree 12 := .close 4 0x8174817387a18731
private theorem box27686_17_gram1501_checked : box27686_17_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1500_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1501_run (by decide +kernel)

private def box27686_17_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1500_right.bind (run row27686Orientation.signs 31 0x862186b996b8967561759541543186217621984061a5978387a14081a62184a0a0738073615275a154a182a152a19571a471a3714371a271527197317031))).map Grid.toRows)
private def box27686_17_gram1502_run0 : Option (Grid 12) := box27686_17_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1502_run0_eq : (box27686_17_gram1500_right.bind (run row27686Orientation.signs 31 0x862186b996b8967561759541543186217621984061a5978387a14081a62184a0a0738073615275a154a182a152a19571a471a3714371a271527197317031)) = box27686_17_gram1502_run0 := by decide +kernel

private theorem box27686_17_gram1502_run : box27686_17_gram1500_right.bind (run row27686Orientation.signs 31 0x862186b996b8967561759541543186217621984061a5978387a14081a62184a0a0738073615275a154a182a152a19571a471a3714371a271527197317031) = box27686_17_gram1502_run0 :=
  box27686_17_gram1502_run0_eq

def box27686_17_gram1502 : Tree 12 := .close 31 0x862186b996b8967561759541543186217621984061a5978387a14081a62184a0a0738073615275a154a182a152a19571a471a3714371a271527197317031
private theorem box27686_17_gram1502_checked : box27686_17_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1500_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1502_run (by decide +kernel)

def box27686_17_gram1500 : Tree 12 := .split 26 0x849098409173817387a1408184a08490978340818490984084a78173a0738073765387a1a051a321507387a275a182a1a471a271 1 7 (-69158710741339) box27686_17_gram1501 box27686_17_gram1502
private theorem box27686_17_gram1500_checked : box27686_17_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1498_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1500_run box27686_17_gram1500_left_eq box27686_17_gram1500_right_eq box27686_17_gram1501_checked box27686_17_gram1502_checked

def box27686_17_gram1498 : Tree 12 := .split 4 0x6320602182737031 1 10 (91901038730146) box27686_17_gram1499 box27686_17_gram1500
private theorem box27686_17_gram1498_checked : box27686_17_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1497_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1498_run box27686_17_gram1498_left_eq box27686_17_gram1498_right_eq box27686_17_gram1499_checked box27686_17_gram1500_checked

private def box27686_17_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1497_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_17_gram1503_run0 : Option (Grid 12) := box27686_17_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1503_run0_eq : (box27686_17_gram1497_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_17_gram1503_run0 := by decide +kernel

private theorem box27686_17_gram1503_run : box27686_17_gram1497_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_17_gram1503_run0 :=
  box27686_17_gram1503_run0_eq

def box27686_17_gram1503 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_17_gram1503_checked : box27686_17_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1497_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1503_run (by decide +kernel)

def box27686_17_gram1497 : Tree 12 := .split 13 0x21303210213032107032a25121303210213082a7327187317531 3 7 (135255063394464) box27686_17_gram1498 box27686_17_gram1503
theorem box27686_17_gram1497_checked : box27686_17_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1496_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1497_run box27686_17_gram1497_left_eq box27686_17_gram1497_right_eq box27686_17_gram1498_checked box27686_17_gram1503_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
