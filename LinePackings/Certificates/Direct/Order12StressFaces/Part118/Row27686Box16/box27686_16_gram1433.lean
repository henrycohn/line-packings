module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1432_left.bind (run row27686Orientation.signs 15 0x60212130321021303210a273213032109240823021308471327187317531))).map Grid.toRows)
private def box27686_16_gram1433_run0 : Option (Grid 12) := box27686_16_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1433_run0_eq : (box27686_16_gram1432_left.bind (run row27686Orientation.signs 15 0x60212130321021303210a273213032109240823021308471327187317531)) = box27686_16_gram1433_run0 := by decide +kernel

private theorem box27686_16_gram1433_run : box27686_16_gram1432_left.bind (run row27686Orientation.signs 15 0x60212130321021303210a273213032109240823021308471327187317531) = box27686_16_gram1433_run0 :=
  box27686_16_gram1433_run0_eq

private def box27686_16_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1433_run0 0 0 3 7 (135303309437561) false).map Grid.toRows)
private def box27686_16_gram1433_left : Option (Grid 12) := box27686_16_gram1433_leftRows.map Grid.ofRows
private theorem box27686_16_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1433_run0 0 0 3 7 (135303309437561) false = box27686_16_gram1433_left := by decide +kernel

private def box27686_16_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1433_run0 0 0 3 7 (135303309437561) true).map Grid.toRows)
private def box27686_16_gram1433_right : Option (Grid 12) := box27686_16_gram1433_rightRows.map Grid.ofRows
private theorem box27686_16_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1433_run0 0 0 3 7 (135303309437561) true = box27686_16_gram1433_right := by decide +kernel

private def box27686_16_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1433_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_16_gram1434_run0 : Option (Grid 12) := box27686_16_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1434_run0_eq : (box27686_16_gram1433_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_16_gram1434_run0 := by decide +kernel

private theorem box27686_16_gram1434_run : box27686_16_gram1433_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_16_gram1434_run0 :=
  box27686_16_gram1434_run0_eq

private def box27686_16_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1434_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram1434_left : Option (Grid 12) := box27686_16_gram1434_leftRows.map Grid.ofRows
private theorem box27686_16_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1434_run0 0 0 1 10 (91492429629098) false = box27686_16_gram1434_left := by decide +kernel

private def box27686_16_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1434_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram1434_right : Option (Grid 12) := box27686_16_gram1434_rightRows.map Grid.ofRows
private theorem box27686_16_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1434_run0 0 0 1 10 (91492429629098) true = box27686_16_gram1434_right := by decide +kernel

private def box27686_16_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1434_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984071a884a781a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_16_gram1435_run0 : Option (Grid 12) := box27686_16_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1435_run0_eq : (box27686_16_gram1434_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984071a884a781a7807387a282a1a471a271)) = box27686_16_gram1435_run0 := by decide +kernel

private theorem box27686_16_gram1435_run : box27686_16_gram1434_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984071a884a781a7807387a282a1a471a271) = box27686_16_gram1435_run0 :=
  box27686_16_gram1435_run0_eq

def box27686_16_gram1435 : Tree 12 := .close 13 0x8174817387a18490984071a884a781a7807387a282a1a471a271
private theorem box27686_16_gram1435_checked : box27686_16_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1434_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1435_run (by decide +kernel)

private def box27686_16_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1434_right.bind (run row27686Orientation.signs 24 0x4081923184909173817384a0408184909840862084a78273a073807387a1a0517051a321507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_16_gram1436_run0 : Option (Grid 12) := box27686_16_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1436_run0_eq : (box27686_16_gram1434_right.bind (run row27686Orientation.signs 24 0x4081923184909173817384a0408184909840862084a78273a073807387a1a0517051a321507387a275a182a1a471a271)) = box27686_16_gram1436_run0 := by decide +kernel

private theorem box27686_16_gram1436_run : box27686_16_gram1434_right.bind (run row27686Orientation.signs 24 0x4081923184909173817384a0408184909840862084a78273a073807387a1a0517051a321507387a275a182a1a471a271) = box27686_16_gram1436_run0 :=
  box27686_16_gram1436_run0_eq

private def box27686_16_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1436_run0 0 0 1 7 (-69337262950518) false).map Grid.toRows)
private def box27686_16_gram1436_left : Option (Grid 12) := box27686_16_gram1436_leftRows.map Grid.ofRows
private theorem box27686_16_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1436_run0 0 0 1 7 (-69337262950518) false = box27686_16_gram1436_left := by decide +kernel

private def box27686_16_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1436_run0 0 0 1 7 (-69337262950518) true).map Grid.toRows)
private def box27686_16_gram1436_right : Option (Grid 12) := box27686_16_gram1436_rightRows.map Grid.ofRows
private theorem box27686_16_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1436_run0 0 0 1 7 (-69337262950518) true = box27686_16_gram1436_right := by decide +kernel

private def box27686_16_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1436_left.bind (run row27686Orientation.signs 3 0x8174817387a1))).map Grid.toRows)
private def box27686_16_gram1437_run0 : Option (Grid 12) := box27686_16_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1437_run0_eq : (box27686_16_gram1436_left.bind (run row27686Orientation.signs 3 0x8174817387a1)) = box27686_16_gram1437_run0 := by decide +kernel

private theorem box27686_16_gram1437_run : box27686_16_gram1436_left.bind (run row27686Orientation.signs 3 0x8174817387a1) = box27686_16_gram1437_run0 :=
  box27686_16_gram1437_run0_eq

def box27686_16_gram1437 : Tree 12 := .close 3 0x8174817387a1
private theorem box27686_16_gram1437_checked : box27686_16_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1436_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1437_run (by decide +kernel)

private def box27686_16_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1436_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762196b861758621762161a5769295415431a62192a0a980984096b884a78173a0738073615275a154a152a1a471a3714371a271827152719731873170318490a4809840))).map Grid.toRows)
private def box27686_16_gram1438_run0 : Option (Grid 12) := box27686_16_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1438_run0_eq : (box27686_16_gram1436_right.bind (run row27686Orientation.signs 32 0x98b69675978395718621762196b861758621762161a5769295415431a62192a0a980984096b884a78173a0738073615275a154a152a1a471a3714371a271827152719731873170318490a4809840)) = box27686_16_gram1438_run0 := by decide +kernel

private def box27686_16_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1438_run0.bind (run row27686Orientation.signs 7 0x98b69675978395718621762196b8))).map Grid.toRows)
private def box27686_16_gram1438_run32 : Option (Grid 12) := box27686_16_gram1438_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1438_run32_eq : (box27686_16_gram1438_run0.bind (run row27686Orientation.signs 7 0x98b69675978395718621762196b8)) = box27686_16_gram1438_run32 := by decide +kernel

private theorem box27686_16_gram1438_run : box27686_16_gram1436_right.bind (run row27686Orientation.signs 39 0x98b69675978395718621762196b861758621762161a5769295415431a62192a0a980984096b884a78173a0738073615275a154a152a1a471a3714371a271827152719731873170318490a4809840) = box27686_16_gram1438_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69675978395718621762196b861758621762161a5769295415431a62192a0a980984096b884a78173a0738073615275a154a152a1a471a3714371a271827152719731873170318490a4809840 box27686_16_gram1438_run0_eq (box27686_16_gram1438_run32_eq)

def box27686_16_gram1438 : Tree 12 := .close 39 0x98b69675978395718621762196b861758621762161a5769295415431a62192a0a980984096b884a78173a0738073615275a154a152a1a471a3714371a271827152719731873170318490a4809840
private theorem box27686_16_gram1438_checked : box27686_16_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1436_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1438_run (by decide +kernel)

def box27686_16_gram1436 : Tree 12 := .split 24 0x4081923184909173817384a0408184909840862084a78273a073807387a1a0517051a321507387a275a182a1a471a271 1 7 (-69337262950518) box27686_16_gram1437 box27686_16_gram1438
private theorem box27686_16_gram1436_checked : box27686_16_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1434_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1436_run box27686_16_gram1436_left_eq box27686_16_gram1436_right_eq box27686_16_gram1437_checked box27686_16_gram1438_checked

def box27686_16_gram1434 : Tree 12 := .split 2 0x82737031 1 10 (91492429629098) box27686_16_gram1435 box27686_16_gram1436
private theorem box27686_16_gram1434_checked : box27686_16_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1433_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1434_run box27686_16_gram1434_left_eq box27686_16_gram1434_right_eq box27686_16_gram1435_checked box27686_16_gram1436_checked

private def box27686_16_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1433_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_16_gram1439_run0 : Option (Grid 12) := box27686_16_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1439_run0_eq : (box27686_16_gram1433_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_16_gram1439_run0 := by decide +kernel

private theorem box27686_16_gram1439_run : box27686_16_gram1433_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_16_gram1439_run0 :=
  box27686_16_gram1439_run0_eq

def box27686_16_gram1439 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_16_gram1439_checked : box27686_16_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1433_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1439_run (by decide +kernel)

def box27686_16_gram1433 : Tree 12 := .split 15 0x60212130321021303210a273213032109240823021308471327187317531 3 7 (135303309437561) box27686_16_gram1434 box27686_16_gram1439
theorem box27686_16_gram1433_checked : box27686_16_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1432_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1433_run box27686_16_gram1433_left_eq box27686_16_gram1433_right_eq box27686_16_gram1434_checked box27686_16_gram1439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
